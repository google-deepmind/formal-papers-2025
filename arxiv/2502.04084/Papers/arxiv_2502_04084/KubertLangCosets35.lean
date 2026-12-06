module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvira Lupoian, "Modular Units on $X_{1}(
   p)$ and Quotients of the Cuspidal Group", arXiv:2502.04084 (v1),
   https://arxiv.org/abs/2502.04084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.TorsionEisenstein
public import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Level-35 Coset Table and Cocycle Data for the Kubert--Lang Counterexample

Finite coset representatives, coboundary potentials, signed weight `klWeight`, and decidable
verification lemmas over `ZMod 35` used in `KubertLangCounterexample35.lean` and `Errata.lean`
to construct a $\Gamma(35)$-invariant modular unit witnessing Erratum 5 (`main.tex:579-593`).
-/

public section

open Matrix
open scoped BigOperators MatrixGroups

namespace Papers.arxiv_2502_04084.KL35

private def klWeightVal35 (x0 x1 : ℕ) : ℤ :=
  let a0 := x1 % 35
  let a1 := (35 - x0 % 35) % 35
  if a0 == 0 then
    if a1 == 4 || a1 == 9 || a1 == 29 || a1 == 14 then -1
    else if a1 == 8 || a1 == 18 || a1 == 23 then 1
    else 0
  else if a0 == 2 || a0 == 4 || a0 == 9 || a0 == 22 || a0 == 29 || a0 == 32 then 1
  else if a0 == 5 || a0 == 10 || a0 == 20 then
    let r := a1 % 5
    if r == 1 then 1 else if r == 2 then -1 else 0
  else if a0 == 7 then
    let r := a1 % 7
    if r == 0 then -1 else if r == 1 || r == 2 || r == 4 then 1 else 0
  else if a0 == 14 then
    let r := a1 % 7
    if r == 1 || r == 2 || r == 4 then -1 else 0
  else 0

/-- Signed weight function on `(ZMod 35)^2` defining the level-35 Kubert--Lang counterexample. -/
def klWeight (x : Fin 2 → ZMod 35) : ℤ :=
  klWeightVal35 (x 0).val (x 1).val

private def klRow35 (x1 lo hi : ℕ) : List (ℕ × ℕ × Bool) :=
  (List.range (hi - lo)).filterMap fun k ↦
    let x0 := lo + k
    let w := klWeightVal35 x0 x1
    if w == 0 then none else some (x0, x1, decide (w = 1))

/-- Explicit chunked support list of the 294 nonzero entries of `klWeight`. -/
def suppChunks35 : List (List (ℕ × ℕ × Bool)) :=
  ([0, 2, 4, 5, 7, 9, 10, 14, 20, 22, 29, 32] : List ℕ).flatMap fun x1 ↦
    [klRow35 x1 0 18, klRow35 x1 18 35]

private def suppPairs35 : List (ℕ × ℕ) :=
  suppChunks35.flatten.map fun p ↦ (p.1, p.2.1)

private def checkAllPairs35 (f : ℕ → ℕ → Bool) : Bool :=
  (List.range 35).all fun c ↦ (List.range 35).all fun e ↦ f c e

private def repBuckets35 : List (List (ℕ × ℕ)) :=
    [[(1, 0), (2, 1), (4, 2), (8, 3)],
     [(0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13),
      (10, 14), (11, 15), (12, 16), (13, 17), (14, 18), (15, 19), (16, 20), (17, 21), (18, 22),
      (19, 23), (20, 24), (21, 25), (22, 26), (23, 27), (24, 28), (25, 29), (26, 30), (27, 31),
      (28, 32), (29, 33), (30, 34), (31, 35), (32, 36), (33, 37), (34, 38)],
     [(0, 39), (1, 40), (2, 41), (3, 42), (4, 43), (5, 44), (6, 45), (7, 46), (8, 47), (9, 48),
      (10, 49), (11, 50), (12, 51), (13, 52), (14, 53), (15, 54), (16, 55), (17, 56), (18, 57),
      (19, 58), (20, 59), (21, 60), (22, 61), (23, 62), (24, 63), (25, 64), (26, 65), (27, 66),
      (28, 67), (29, 68), (30, 69), (31, 70), (32, 71), (33, 72), (34, 73)],
     [],
     [(0, 74), (1, 75), (2, 76), (3, 77), (4, 78), (5, 79), (6, 80), (7, 81), (8, 82), (9, 83),
      (10, 84), (11, 85), (12, 86), (13, 87), (14, 88), (15, 89), (16, 90), (17, 91), (18, 92),
      (19, 93), (20, 94), (21, 95), (22, 96), (23, 97), (24, 98), (25, 99), (26, 100), (27, 101),
      (28, 102), (29, 103), (30, 104), (31, 105), (32, 106), (33, 107), (34, 108)],
     [(1, 109), (2, 110), (3, 111), (4, 112), (6, 113), (7, 114), (8, 115), (9, 116), (11, 117),
      (12, 118), (13, 119), (14, 120), (16, 121), (17, 122), (18, 123), (19, 124), (21, 125),
      (22, 126), (23, 127), (24, 128), (26, 129), (27, 130), (28, 131), (29, 132), (31, 133),
      (32, 134), (33, 135), (34, 136)],
     [],
     [(1, 137), (2, 138), (3, 139), (4, 140), (5, 141), (6, 142), (8, 143), (12, 144), (15, 145),
      (19, 146)],
     [(0, 147), (1, 148), (2, 149), (3, 150), (4, 151), (5, 152), (6, 153), (7, 154), (8, 155),
      (9, 156), (10, 157), (11, 158), (12, 159), (13, 160), (14, 161), (15, 162), (16, 163),
      (17, 164), (18, 165), (19, 166), (20, 167), (21, 168), (22, 169), (23, 170), (24, 171),
      (25, 172), (26, 173), (27, 174), (28, 175), (29, 176), (30, 177), (31, 178), (32, 179),
      (33, 180), (34, 181)],
     [], [], [], [], [],
     [(1, 182), (2, 183), (3, 184), (4, 185), (5, 186), (6, 187), (8, 188), (12, 189), (15, 190),
      (19, 191)],
     [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

/-- Representatives of the 192 cosets of `⟨T, D₁₁, -I⟩` in `SL(2, ZMod 35)`. -/
def matList35 : List (ℕ × ℕ × ℕ × ℕ) :=
    [(1, 0, 0, 1), (27, 5, 0, 13), (29, 1, 0, 29), (13, 5, 0, 27), (0, 34, 1, 0), (0, 34, 1, 1),
     (0, 34, 1, 2), (0, 34, 1, 3), (0, 34, 1, 4), (0, 34, 1, 5), (0, 34, 1, 6), (0, 34, 1, 7),
     (0, 34, 1, 8), (0, 34, 1, 9), (0, 34, 1, 10), (0, 34, 1, 11), (0, 34, 1, 12),
     (0, 34, 1, 13), (0, 34, 1, 14), (28, 11, 19, 5), (28, 4, 19, 24), (28, 32, 19, 8),
     (23, 5, 19, 27), (34, 0, 11, 34), (31, 1, 19, 30), (31, 5, 11, 21), (31, 1, 11, 32),
     (31, 32, 11, 8), (31, 28, 11, 19), (31, 24, 11, 30), (31, 20, 11, 6), (27, 5, 19, 23),
     (27, 5, 11, 28), (27, 32, 11, 4), (34, 4, 1, 30), (34, 3, 1, 31), (34, 2, 1, 32),
     (34, 1, 1, 33), (34, 0, 1, 34), (30, 27, 22, 0), (34, 34, 2, 1), (32, 5, 13, 13),
     (34, 33, 2, 3), (32, 2, 13, 26), (34, 32, 2, 5), (32, 34, 13, 4), (34, 31, 2, 7),
     (27, 11, 13, 17), (34, 1, 3, 31), (27, 3, 13, 30), (34, 0, 3, 34), (27, 30, 13, 8),
     (34, 34, 3, 2), (27, 22, 13, 21), (34, 33, 3, 5), (27, 14, 13, 34), (34, 32, 3, 8),
     (33, 5, 3, 27), (34, 31, 3, 11), (33, 3, 3, 30), (34, 30, 3, 14), (33, 1, 3, 33),
     (34, 29, 3, 17), (33, 34, 3, 1), (34, 28, 3, 20), (33, 32, 3, 4), (34, 27, 3, 23),
     (33, 30, 3, 7), (34, 26, 3, 26), (34, 2, 2, 30), (30, 2, 22, 26), (34, 1, 2, 32),
     (30, 32, 22, 13), (34, 0, 2, 34), (34, 29, 6, 0), (32, 34, 4, 1), (33, 30, 9, 22),
     (34, 34, 4, 3), (30, 1, 29, 29), (32, 31, 4, 5), (28, 3, 9, 31), (34, 33, 4, 7),
     (30, 31, 29, 23), (32, 28, 4, 9), (28, 31, 9, 5), (34, 0, 6, 34), (22, 5, 31, 23),
     (32, 25, 4, 13), (28, 24, 9, 14), (34, 34, 6, 5), (20, 4, 6, 24), (24, 3, 29, 27),
     (16, 11, 31, 17), (34, 33, 6, 11), (30, 4, 6, 30), (33, 3, 9, 21), (34, 3, 4, 22),
     (34, 32, 6, 17), (32, 8, 4, 24), (33, 1, 9, 30), (34, 2, 4, 26), (34, 31, 6, 23),
     (32, 5, 4, 28), (33, 34, 9, 4), (34, 1, 4, 30), (34, 30, 6, 29), (32, 2, 4, 32),
     (33, 32, 9, 13), (34, 0, 4, 34), (31, 34, 5, 1), (33, 34, 5, 2), (32, 33, 5, 3),
     (34, 34, 5, 4), (31, 30, 5, 6), (33, 32, 5, 7), (32, 30, 5, 8), (34, 33, 5, 9),
     (24, 4, 30, 24), (33, 30, 5, 12), (32, 27, 5, 13), (34, 32, 5, 14), (24, 28, 30, 19),
     (33, 28, 5, 17), (32, 24, 5, 18), (34, 31, 5, 19), (24, 17, 30, 14), (33, 26, 5, 22),
     (32, 21, 5, 23), (34, 30, 5, 24), (31, 7, 5, 26), (33, 3, 5, 27), (32, 4, 5, 28),
     (34, 1, 5, 29), (31, 3, 5, 31), (33, 1, 5, 32), (32, 1, 5, 33), (34, 0, 5, 34),
     (30, 27, 7, 11), (30, 2, 7, 32), (31, 1, 7, 33), (30, 32, 7, 4), (31, 32, 7, 5),
     (33, 1, 7, 31), (30, 22, 7, 18), (31, 28, 7, 12), (32, 2, 7, 30), (34, 0, 7, 34),
     (30, 13, 8, 0), (30, 27, 12, 19), (32, 21, 8, 2), (30, 33, 8, 3), (31, 1, 23, 29),
     (32, 33, 8, 5), (24, 16, 18, 31), (34, 34, 8, 7), (18, 5, 27, 27), (30, 22, 12, 31),
     (28, 2, 17, 30), (30, 28, 8, 11), (31, 32, 23, 17), (32, 30, 8, 13), (24, 5, 18, 14),
     (34, 33, 8, 15), (32, 7, 8, 16), (32, 1, 23, 27), (28, 30, 17, 12), (30, 23, 8, 19),
     (30, 2, 12, 30), (32, 27, 8, 21), (30, 8, 8, 22), (34, 32, 8, 23), (32, 4, 8, 24),
     (24, 3, 18, 30), (32, 1, 17, 29), (30, 18, 8, 27), (30, 32, 12, 7), (32, 24, 8, 29),
     (30, 3, 8, 30), (34, 31, 8, 31), (32, 1, 8, 32), (24, 27, 18, 13), (34, 0, 8, 34),
     (30, 31, 14, 11), (30, 1, 14, 32), (22, 8, 21, 22), (32, 33, 14, 9), (17, 11, 14, 5),
     (24, 7, 14, 26), (27, 3, 21, 27), (22, 30, 21, 8), (32, 1, 14, 30), (34, 0, 14, 34)]

/-- Explicit 0-coboundary potentials `0 ≤ α < 140` on the 192 cosets. -/
def alpList35 : List ℕ :=
    [0, 77, 126, 119, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62,
     58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2, 138, 134, 130, 77, 9, 81, 13, 85,
     17, 89, 21, 93, 25, 97, 29, 101, 33, 105, 37, 109, 41, 113, 45, 117, 49, 121, 53, 125, 57,
     129, 61, 133, 65, 137, 69, 1, 73, 5, 0, 72, 4, 76, 8, 80, 12, 84, 16, 88, 20, 92, 24, 96,
     28, 100, 32, 104, 36, 108, 40, 112, 44, 116, 48, 120, 52, 124, 56, 128, 60, 132, 64, 136,
     68, 104, 65, 121, 42, 64, 105, 101, 42, 24, 5, 81, 42, 124, 45, 61, 42, 84, 85, 41, 42, 44,
     125, 21, 42, 4, 25, 1, 42, 56, 28, 42, 112, 42, 42, 0, 42, 84, 42, 119, 31, 83, 135, 47, 99,
     11, 63, 115, 27, 79, 131, 43, 95, 7, 59, 111, 23, 75, 127, 39, 91, 3, 55, 107, 19, 71, 123,
     35, 87, 139, 51, 103, 15, 67, 49, 77, 77, 133, 105, 49, 105, 133, 21, 21]

/-- Right-multiplication action of `S` on the 192 coset indices. -/
def stepSList35 : List ℕ :=
    [4, 39, 74, 147, 0, 38, 73, 50, 108, 136, 85, 146, 181, 93, 128, 23, 158, 55, 191, 121, 28,
     163, 166, 15, 124, 182, 58, 171, 20, 117, 90, 148, 137, 98, 109, 75, 63, 40, 5, 1, 37, 72,
     61, 107, 135, 96, 139, 180, 77, 119, 7, 169, 71, 184, 134, 17, 179, 150, 26, 111, 183, 42,
     160, 36, 126, 106, 149, 138, 87, 110, 76, 52, 41, 6, 2, 35, 70, 48, 105, 133, 83, 142, 178,
     80, 129, 10, 156, 68, 187, 132, 30, 176, 153, 13, 113, 185, 45, 173, 33, 116, 103, 151, 140,
     100, 112, 78, 65, 43, 8, 34, 69, 59, 104, 94, 145, 177, 99, 29, 167, 49, 190, 19, 157, 172,
     24, 186, 64, 162, 14, 84, 152, 141, 89, 79, 54, 44, 9, 32, 67, 46, 102, 131, 81, 175, 154,
     114, 11, 3, 31, 66, 57, 101, 130, 92, 144, 174, 86, 122, 16, 165, 62, 189, 127, 21, 170,
     159, 22, 118, 188, 51, 164, 27, 123, 97, 155, 143, 91, 115, 82, 56, 47, 12, 25, 60, 53, 95,
     125, 88, 168, 161, 120, 18]

/-- Right-multiplication action of `T` on the 192 coset indices. -/
def stepTList35 : List ℕ :=
    [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
     26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 4, 41, 42, 43, 44, 45, 46, 47, 48, 49,
     50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
     73, 39, 40, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97,
     98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 74, 75, 76, 77, 113, 114, 115, 116,
     117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134,
     135, 136, 109, 110, 111, 112, 143, 140, 141, 137, 144, 139, 145, 146, 138, 142, 155, 156,
     157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174,
     175, 176, 177, 178, 179, 180, 181, 147, 148, 149, 150, 151, 152, 153, 154, 190, 182, 189,
     188, 191, 186, 183, 187, 185, 184]

private def dbarList35 : List ℕ := [1, 11, 16, 19, 24, 34]

private def minKey35 (c e : ℕ) : ℕ :=
  dbarList35.foldl (fun best d ↦
    let k := ((d * c) % 35) * 35 + (d * e) % 35
    if k < best then k else best) 1225

private def lookupBucket35 (e : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (e0, idx) :: rest => if e == e0 then some idx else lookupBucket35 e rest

private def cosetOpt35 (c e : ℕ) : Option ℕ :=
  let k := minKey35 c e
  lookupBucket35 (k % 35) (repBuckets35[k / 35]!)

private def bucketBounds35 : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | next, b :: rest =>
    (b.zipIdx next).all (fun ((_, u), idx) ↦ u == idx) &&
      bucketBounds35 (next + b.length) rest

/-- Chunk sum for the `S`-cocycle modulo `117600`. -/
def sumChunkS35 (a b c e : ℕ) (ch : List (ℕ × ℕ × Bool)) : ℕ :=
  ch.foldl (fun acc (y0, y1, pos) ↦
    let x0 := (a * y0 + b * y1) % 35
    let x1 := (c * y0 + e * y1) % 35
    let term := if x0 == 0 || x1 == 0 then 0 else 48 * x0 * x1 + 132300 - 840 * (x0 + x1)
    acc + (if pos then term else 235200 - term)) 0

/-- Chunk sum for the `T`-cocycle modulo `117600`. -/
def sumChunkT35 (c e : ℕ) (ch : List (ℕ × ℕ × Bool)) : ℕ :=
  ch.foldl (fun acc (y0, y1, pos) ↦
    let x1 := (c * y0 + e * y1) % 35
    let term := 24 * x1 * x1 + 122500 - 840 * x1
    acc + (if pos then term else 235200 - term)) 0

/-- Full `S`-cocycle sum modulo `117600`. -/
def sumS35 (a b c e : ℕ) : ℕ :=
  suppChunks35.foldl (fun acc ch ↦ acc + sumChunkS35 a b c e ch) 0

/-- Full `T`-cocycle sum modulo `117600`. -/
def sumT35 (c e : ℕ) : ℕ :=
  suppChunks35.foldl (fun acc ch ↦ acc + sumChunkT35 c e ch) 0

private def rowCheck35 (u : ℕ × ℕ × ℕ × ℕ) (au vS vT : ℕ) : Bool :=
  let (a, b, c, e) := u
  let ia := e
  let ib := (35 - b) % 35
  let ic := (35 - c) % 35
  let ie := a
  let sS := sumS35 ia ib ic ie
  let sT := sumT35 ic ie
  let aS := alpList35[vS]!
  let aT := alpList35[vT]!
  let rS := (sS + (140 - aS + au) * 840) % 117600
  let rT := (sT + (140 - aT + au) * 840) % 117600
  (rS == 0) && (rT == 0)

private def checkBatch35 (k : ℕ) : Bool :=
  ((matList35.zip (alpList35.zip (stepSList35.zip stepTList35))).drop (k * 16)).take 16 |>.all
    fun (m, (au, (vS, vT))) ↦ rowCheck35 m au vS vT

private def matRowValid35 (u : ℕ) (m : ℕ × ℕ × ℕ × ℕ) (vS vT : ℕ) : Bool :=
  let (a, b, c, e) := m
  a < 35 && b < 35 && c < 35 && e < 35 &&
  (a * e + (35 - b) * c) % 35 == 1 &&
  cosetOpt35 c e == some u &&
  cosetOpt35 e ((35 - c) % 35) == some vS &&
  cosetOpt35 c ((c + e) % 35) == some vT &&
  vS < 192 && vT < 192

private def matBatchValid35 (k : ℕ) : Bool :=
  (((List.range 192).zip (matList35.zip (stepSList35.zip stepTList35))).drop
    (k * 24)).take 24 |>.all fun (u, (m, (vS, vT))) ↦ matRowValid35 u m vS vT

/-- Scaled second Bernoulli numerator `420 * (35/2) * B₂(k/35)`. -/
def wb2Val35 (k : ℕ) : ℤ :=
  6 * (k : ℤ) * k - 210 * k + 1225

/-- Exact quotient `(wb2Val35 k - 1) / 12`. -/
def qPoly35 (k : ℕ) : ℤ :=
  (6 * (k : ℤ) * k - 210 * k + 1224) / 12

/-- Linear relation `wb2Val35 k = 1 + 12 * qPoly35 k`. -/
lemma wb2Val35_eq_one_add_twelve_qPoly35 (k : ℕ) :
    wb2Val35 k = 1 + 12 * qPoly35 k := by
  have hdvd : (12 : ℤ) ∣ 6 * (k : ℤ) * k - 210 * k + 1224 := by
    rcases Int.even_or_odd (k : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨2 * r * r - 35 * r + 102, by rw [hr]; ring⟩
    · exact ⟨2 * r * r - 33 * r + 85, by rw [hr]; ring⟩
  rw [wb2Val35, qPoly35, Int.mul_ediv_cancel' hdvd]
  ring

/-- Real cast evaluation of `wb2Val35 k`. -/
lemma wb2Val35_cast (k : ℕ) :
    (wb2Val35 k : ℝ) = 6 * (k : ℝ) * k - 210 * k + 1225 := by
  simp [wb2Val35]

/-- Twelve selected cusp parameters `(0, c)` of `X(35)`. -/
def csList35 : List ℕ := [1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 16, 17]

/-- Explicit element list of `csList35`. -/
lemma csList35_eq : csList35 = [1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 16, 17] := by
  simp [csList35]

private def sumChunkCusp35 (c : ℕ) (ch : List (ℕ × ℕ × Bool)) : ℤ :=
  ch.foldl (fun acc (y0, _y1, pos) ↦
    let k := ((35 - y0) * c) % 35
    acc + (if pos then wb2Val35 k else -wb2Val35 k)) 0

/-- Scaled cusp order `840 * ord_{(0, c)}(klCounterexample)`. -/
def cuspOrder840_35 (c : ℕ) : ℤ :=
  suppChunks35.foldl (fun acc ch ↦ acc + sumChunkCusp35 c ch) 0

private lemma klWeightVal35_00 : klWeightVal35 0 0 = 0 := by decide

private lemma klWeightVal35_T :
    checkAllPairs35 (fun x0 x1 ↦
      klWeightVal35 ((x0 + 35 - x1) % 35) x1 == klWeightVal35 x0 x1) = true := by decide

private lemma klWeightVal35_D11 :
    checkAllPairs35 (fun x0 x1 ↦
      klWeightVal35 ((11 * x0) % 35) ((16 * x1) % 35) == klWeightVal35 x0 x1) = true := by
  decide

private lemma list_all_flatten {α : Type*} (L : List (List α)) (p : α → Bool) :
    L.flatten.all p = L.all (fun ch ↦ ch.all p) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private lemma suppChunks35_chunks_sound :
    suppChunks35.all (fun ch ↦ ch.all (fun (x0, x1, pos) ↦
      x0 < 35 && x1 < 35 && klWeightVal35 x0 x1 == (if pos then 1 else -1))) = true := by
  decide

private lemma suppChunks35_sound :
    suppChunks35.flatten.all (fun (x0, x1, pos) ↦
      x0 < 35 && x1 < 35 && klWeightVal35 x0 x1 == (if pos then 1 else -1)) = true := by
  rw [list_all_flatten]
  exact suppChunks35_chunks_sound

private lemma suppChunks35_complete :
    checkAllPairs35 (fun x0 x1 ↦
      klWeightVal35 x0 x1 == 0 || (x0, x1) ∈ suppPairs35) = true := by decide

private lemma minKey35_dbar_1 :
    checkAllPairs35 (fun c e ↦ minKey35 ((11 * c) % 35) ((11 * e) % 35) == minKey35 c e) =
      true := by decide

private lemma minKey35_dbar_2 :
    checkAllPairs35 (fun c e ↦ minKey35 ((19 * c) % 35) ((19 * e) % 35) == minKey35 c e) =
      true := by decide

private lemma minKey35_dbar_3 :
    checkAllPairs35 (fun c e ↦ minKey35 ((34 * c) % 35) ((34 * e) % 35) == minKey35 c e) =
      true := by decide

private lemma minKey35_lt_1225 :
    checkAllPairs35 (fun c e ↦ minKey35 c e < 1225) = true := by decide

private lemma cosetOpt35_some_of_coprime :
    checkAllPairs35 (fun c e ↦
      Nat.gcd (Nat.gcd c e) 35 != 1 || (cosetOpt35 c e).isSome) = true := by decide

private lemma repBuckets35_bounds : bucketBounds35 0 repBuckets35 = true := by decide

private lemma repBuckets35_len : repBuckets35.length = 35 := rfl

/-- Exact length `192` of the coset tables. -/
lemma lists35_len :
    matList35.length = 192 ∧ alpList35.length = 192 ∧
      stepSList35.length = 192 ∧ stepTList35.length = 192 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Base potential value at the identity coset `0`. -/
lemma alpList35_zero : alpList35[0]! = 0 := by decide

/-- Upper bound `< 140` on all potential values in `alpList35`. -/
lemma alpList35_lt : ∀ x ∈ alpList35, x < 140 := by
  have h : alpList35.all (· < 140) = true := by decide
  exact fun x hx ↦ by simpa using List.all_eq_true.mp h x hx

private lemma dbar_group_ok :
    dbarList35.all (fun d1 ↦
      (dbarList35.any fun d1i ↦ (d1 * d1i) % 35 == 1) &&
      dbarList35.all fun d2 ↦
        ([false, true] : List Bool).any fun s ↦
          ([0, 1, 2] : List ℕ).any fun k ↦
            (d1 * ((if s then 34 else 1) * (16 ^ k % 35))) % 35 == d2 % 35) = true := by
  decide

private lemma termS35_bounds_check :
    checkAllPairs35 (fun x0 x1 ↦
      840 * (x0 + x1) ≤ 48 * x0 * x1 + 132300 &&
        48 * x0 * x1 + 132300 - 840 * (x0 + x1) ≤ 235200) = true := by decide

private lemma termT35_bounds_check :
    (List.range 35).all (fun x1 ↦
      840 * x1 ≤ 24 * x1 * x1 + 122500 &&
        24 * x1 * x1 + 122500 - 840 * x1 ≤ 235200) = true := by decide

private lemma matList35_valid_0 : matBatchValid35 0 = true := by decide
private lemma matList35_valid_1 : matBatchValid35 1 = true := by decide
private lemma matList35_valid_2 : matBatchValid35 2 = true := by decide
private lemma matList35_valid_3 : matBatchValid35 3 = true := by decide
private lemma matList35_valid_4 : matBatchValid35 4 = true := by decide
private lemma matList35_valid_5 : matBatchValid35 5 = true := by decide
private lemma matList35_valid_6 : matBatchValid35 6 = true := by decide
private lemma matList35_valid_7 : matBatchValid35 7 = true := by decide

private lemma ok35_0 : checkBatch35 0 = true := by decide
private lemma ok35_1 : checkBatch35 1 = true := by decide
private lemma ok35_2 : checkBatch35 2 = true := by decide
private lemma ok35_3 : checkBatch35 3 = true := by decide
private lemma ok35_4 : checkBatch35 4 = true := by decide
private lemma ok35_5 : checkBatch35 5 = true := by decide
private lemma ok35_6 : checkBatch35 6 = true := by decide
private lemma ok35_7 : checkBatch35 7 = true := by decide
private lemma ok35_8 : checkBatch35 8 = true := by decide
private lemma ok35_9 : checkBatch35 9 = true := by decide
private lemma ok35_10 : checkBatch35 10 = true := by decide
private lemma ok35_11 : checkBatch35 11 = true := by decide

/-- Sum of scaled orders of `klCounterexample` across the 12 cusps in `csList35` equals `2520`. -/
theorem sum_cs_wb2_kl35 : (csList35.map cuspOrder840_35).sum = 2520 := by decide

/-- For every residue `a₁ < 35`, the 12-cusp sum of `qPoly35` is even. -/
theorem sum_cs_Q_even35 :
    ∀ a1 < 35, 2 ∣ (csList35.map fun c ↦ qPoly35 ((a1 * c) % 35)).sum := by
  have hall : (List.range 35).all (fun a1 ↦
      (csList35.map fun c ↦ qPoly35 ((a1 * c) % 35)).sum % 2 == 0) = true := by decide
  intro a1 ha1
  have h := List.all_eq_true.mp hall a1 (List.mem_range.mpr ha1)
  exact Int.dvd_of_emod_eq_zero (by simpa using h)

private lemma checkAllPairs35_spec {f : ℕ → ℕ → Bool} (hf : checkAllPairs35 f = true)
    {c e : ℕ} (hc : c < 35) (he : e < 35) : f c e = true := by
  simp only [checkAllPairs35, List.all_eq_true, List.mem_range] at hf
  exact hf c hc e he

/-- Positivity and upper bounds for `sumChunkS35` terms. -/
lemma termS35_bounds {x0 x1 : ℕ} (hx0 : x0 < 35) (hx1 : x1 < 35) :
    840 * (x0 + x1) ≤ 48 * x0 * x1 + 132300 ∧
      48 * x0 * x1 + 132300 - 840 * (x0 + x1) ≤ 235200 := by
  have h := checkAllPairs35_spec termS35_bounds_check hx0 hx1
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h

/-- Positivity and upper bounds for `sumChunkT35` terms. -/
lemma termT35_bounds {x1 : ℕ} (hx1 : x1 < 35) :
    840 * x1 ≤ 24 * x1 * x1 + 122500 ∧ 24 * x1 * x1 + 122500 - 840 * x1 ≤ 235200 := by
  have h := List.all_eq_true.mp termT35_bounds_check x1 (List.mem_range.mpr hx1)
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h

/-- List `foldl` addition lemma for `ℕ`. -/
lemma foldl_add_nat {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp [ih, add_assoc]

/-- List `foldl` addition lemma for `ℤ`. -/
lemma foldl_add_int {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp [ih, add_assoc]

/-- Expansion of `cuspOrder840_35 c` as a nested chunk sum. -/
lemma cuspOrder840_35_eq_sum (c : ℕ) :
    cuspOrder840_35 c =
      (suppChunks35.map fun ch ↦
        (ch.map fun p ↦ (if p.2.2 then (1 : ℤ) else -1) *
          wb2Val35 (((35 - p.1) * c) % 35)).sum).sum := by
  rw [cuspOrder840_35, foldl_add_int, zero_add]
  congr 1
  refine List.map_congr_left fun ch _ ↦ ?_
  rw [sumChunkCusp35, foldl_add_int, zero_add]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  cases p.2.2 <;> simp

/-- Expansion of `sumChunkS35` as a list sum. -/
lemma sumChunkS35_eq_sum (a b c e : ℕ) (ch : List (ℕ × ℕ × Bool)) :
    sumChunkS35 a b c e ch = (ch.map fun (y0, y1, pos) ↦
      let x0 := (a * y0 + b * y1) % 35
      let x1 := (c * y0 + e * y1) % 35
      let term := if x0 == 0 || x1 == 0 then 0 else 48 * x0 * x1 + 132300 - 840 * (x0 + x1)
      if pos then term else 235200 - term).sum := by
  rw [sumChunkS35, foldl_add_nat, zero_add]

/-- Expansion of `sumChunkT35` as a list sum. -/
lemma sumChunkT35_eq_sum (c e : ℕ) (ch : List (ℕ × ℕ × Bool)) :
    sumChunkT35 c e ch = (ch.map fun (y0, y1, pos) ↦
      let x1 := (c * y0 + e * y1) % 35
      let term := 24 * x1 * x1 + 122500 - 840 * x1
      if pos then term else 235200 - term).sum := by
  rw [sumChunkT35, foldl_add_nat, zero_add]

/-- Expansion of `sumS35` as a sum over `suppChunks35`. -/
lemma sumS35_eq_sum (a b c e : ℕ) :
    sumS35 a b c e = (suppChunks35.map fun ch ↦ sumChunkS35 a b c e ch).sum := by
  rw [sumS35, foldl_add_nat, zero_add]

/-- Expansion of `sumT35` as a sum over `suppChunks35`. -/
lemma sumT35_eq_sum (c e : ℕ) :
    sumT35 c e = (suppChunks35.map fun ch ↦ sumChunkT35 c e ch).sum := by
  rw [sumT35, foldl_add_nat, zero_add]

private lemma sum_flatten_map {α β : Type*} [AddCommMonoid β] (L : List (List α))
    (f : α → β) : (L.flatten.map f).sum = (L.map fun ch ↦ (ch.map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatten_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

private lemma list_sum_map_toFinset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (hl : l.Nodup) (f : α → β) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons] at hl
    simp [hl.1, ih hl.2]

/-- Residue of `-z` in `ZMod 35`. -/
lemma zmod35_neg_val (z : ZMod 35) : (-z).val = (35 - z.val) % 35 := by
  rcases Nat.eq_zero_or_pos z.val with hz | hp
  · have hz' : z = 0 := (ZMod.val_eq_zero _).mp hz
    simp [hz']
  · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hp
    rw [ZMod.neg_val]
    simp [hz0, Nat.mod_eq_of_lt (by omega : 35 - z.val < 35)]

/-- The signed weight vanishes at `0`. -/
lemma klWeight_zero : klWeight 0 = 0 := klWeightVal35_00

/-- Nonzero weight forces a nonzero torsion point. -/
lemma ne_zero_of_klWeight_ne_zero {x : Fin 2 → ZMod 35} (hx : klWeight x ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  exact hx klWeight_zero

/-- Invariance of `klWeight` under `T⁻¹`. -/
lemma klWeight_T_inv (x : Fin 2 → ZMod 35) :
    klWeight (TorsionEisenstein.sl2Action ModularGroup.T⁻¹ x) = klWeight x := by
  have h0 : (x 0 - x 1).val = ((x 0).val + 35 - (x 1).val) % 35 := by
    rw [sub_eq_add_neg, ZMod.val_add, zmod35_neg_val (x 1)]
    have h0' := (x 0).val_lt
    have h1 := (x 1).val_lt
    rcases Nat.eq_zero_or_pos (x 1).val with hz | hp
    · simp [hz, Nat.mod_eq_of_lt h0']
    · have hlt35 : 35 - (x 1).val < 35 := by omega
      rw [Nat.mod_eq_of_lt hlt35, ← Nat.add_sub_assoc h1.le]
  have hspec := beq_iff_eq.mp (checkAllPairs35_spec klWeightVal35_T (x 0).val_lt (x 1).val_lt)
  simpa only [TorsionEisenstein.sl2Action_T_inv, klWeight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h0] using hspec

/-- Invariance of `klWeight` under `diag(11, 16)`. -/
lemma klWeight_D11 (x : Fin 2 → ZMod 35) :
    klWeight ![11 * x 0, 16 * x 1] = klWeight x := by
  have h0 : ((11 * x 0 : ZMod 35).val) = (11 * (x 0).val) % 35 := by
    rw [ZMod.val_mul]; rfl
  have h1 : ((16 * x 1 : ZMod 35).val) = (16 * (x 1).val) % 35 := by
    rw [ZMod.val_mul]; rfl
  have hspec := beq_iff_eq.mp (checkAllPairs35_spec klWeightVal35_D11 (x 0).val_lt (x 1).val_lt)
  simpa only [klWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    h0, h1] using hspec

/-- Torsion coordinate corresponding to an entry `(x0, x1, pos)` of `suppChunks35`. -/
def klCoord35 (p : ℕ × ℕ × Bool) : Fin 2 → ZMod 35 :=
  ![(p.1 : ZMod 35), (p.2.1 : ZMod 35)]

/-- First coordinate of `klCoord35`. -/
@[simp] lemma klCoord35_zero (p : ℕ × ℕ × Bool) : klCoord35 p 0 = (p.1 : ZMod 35) := by
  simp [klCoord35]

/-- Second coordinate of `klCoord35`. -/
@[simp] lemma klCoord35_one (p : ℕ × ℕ × Bool) : klCoord35 p 1 = (p.2.1 : ZMod 35) := by
  simp [klCoord35]

/-- Bounds and weight formula for elements of `suppChunks35.flatten`. -/
lemma mem_suppChunks35_spec {p : ℕ × ℕ × Bool} (hp : p ∈ suppChunks35.flatten) :
    p.1 < 35 ∧ p.2.1 < 35 ∧ klWeight (klCoord35 p) = (if p.2.2 then 1 else -1) := by
  have hall := List.all_eq_true.mp suppChunks35_sound p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  rcases hall with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨h1, h2, ?_⟩
  simpa [klWeight, klCoord35, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h3

/-- Specification of entries in any chunk `ch ∈ suppChunks35`. -/
lemma suppChunks35_elem_spec {ch : List (ℕ × ℕ × Bool)} (hch : ch ∈ suppChunks35)
    {p : ℕ × ℕ × Bool} (hp : p ∈ ch) : p.1 < 35 ∧ p.2.1 < 35 ∧ klCoord35 p ≠ 0 := by
  have hp_flat : p ∈ suppChunks35.flatten := List.mem_flatten.mpr ⟨ch, hch, hp⟩
  obtain ⟨h1, h2, hw⟩ := mem_suppChunks35_spec hp_flat
  exact ⟨h1, h2, ne_zero_of_klWeight_ne_zero (by rw [hw]; split_ifs <;> decide)⟩

/-- Support finset of `klWeight` inside `(ZMod 35)^2`. -/
def suppFinset35 : Finset (Fin 2 → ZMod 35) :=
  (Finset.univ : Finset (Fin 2 → ZMod 35)).filter fun x ↦ klWeight x ≠ 0

/-- Membership in `suppFinset35` holds iff `klWeight x ≠ 0`. -/
@[simp] lemma mem_suppFinset35 {x : Fin 2 → ZMod 35} : x ∈ suppFinset35 ↔ klWeight x ≠ 0 := by
  simp [suppFinset35]

private lemma suppFinset35_eq_toFinset :
    suppFinset35 = (suppChunks35.flatten.map klCoord35).toFinset := by
  ext x
  simp only [suppFinset35, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_map]
  constructor
  · intro hx
    have hcomp := checkAllPairs35_spec suppChunks35_complete (x 0).val_lt (x 1).val_lt
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcomp
    rcases hcomp with h0 | hmem
    · exact absurd h0 hx
    · simp only [suppPairs35, List.mem_map] at hmem
      obtain ⟨p, hp, hpeq⟩ := hmem
      refine ⟨p, hp, ?_⟩
      ext j
      fin_cases j
      · have h0' : p.1 = (x 0).val := congrArg Prod.fst hpeq
        simp [klCoord35, h0']
      · have h1' : p.2.1 = (x 1).val := congrArg Prod.snd hpeq
        simp [klCoord35, h1']
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨_, _, hw⟩ := mem_suppChunks35_spec hp
    rw [hw]
    split_ifs <;> decide

private lemma mem_klRow35 {x1 lo hi : ℕ} {p : ℕ × ℕ × Bool} (hp : p ∈ klRow35 x1 lo hi) :
    lo ≤ p.1 ∧ p.1 < hi ∧ p.2.1 = x1 := by
  simp only [klRow35, List.mem_filterMap, List.mem_range] at hp
  rcases hp with ⟨k, hk, hfk⟩
  split_ifs at hfk with hw
  simp only [Option.some.injEq] at hfk
  subst hfk
  exact ⟨Nat.le_add_right _ _, by omega, rfl⟩

private lemma nodup_filterMap_of_inj {α β : Type*} {l : List α} {f : α → Option β}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, ∀ c, f a = some c → f b = some c → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hl' : (l.filterMap f).Nodup := ih hl.2 fun x hx y hy c hfx hfy ↦
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) c hfx hfy
    cases hfa : f a with
    | none => simpa [List.filterMap_cons, hfa] using hl'
    | some c =>
      rw [List.filterMap_cons, hfa, List.nodup_cons]
      refine ⟨?_, hl'⟩
      intro hc
      rw [List.mem_filterMap] at hc
      rcases hc with ⟨b, hb, hfb⟩
      have hab := hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) c hfa hfb
      exact hl.1 (hab ▸ hb)

private lemma nodup_flatMap_of_disjoint {α β : Type*} {l : List α} {g : α → List β}
    (hl : l.Nodup) (hg : ∀ a ∈ l, (g a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, ∀ x ∈ g a, x ∈ g b → a = b) :
    (l.flatMap g).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hg a List.mem_cons_self,
      ih hl.2 (fun b hb ↦ hg b (List.mem_cons_of_mem _ hb))
        (fun x hx y hy z hzx hzy ↦
          hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) z hzx hzy),
      ?_⟩
    intro x hxa y hy_rest hxy
    subst hxy
    rw [List.mem_flatMap] at hy_rest
    rcases hy_rest with ⟨b, hb, hxb⟩
    have hab := hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) x hxa hxb
    exact hl.1 (hab ▸ hb)

private lemma klRow35_map_klCoord_nodup (x1 lo hi : ℕ) (hhi : hi ≤ 35) :
    ((klRow35 x1 lo hi).map klCoord35).Nodup := by
  have heq : (klRow35 x1 lo hi).map klCoord35 =
      (List.range (hi - lo)).filterMap fun k ↦
        let w := klWeightVal35 (lo + k) x1
        if w == 0 then none else some (klCoord35 (lo + k, x1, decide (w = 1))) := by
    simp only [klRow35, List.map_filterMap]
    congr 1
    funext k
    split_ifs <;> simp
  rw [heq]
  refine nodup_filterMap_of_inj List.nodup_range ?_
  intro a ha b hb c hfa hfb
  rw [List.mem_range] at ha hb
  dsimp only at hfa hfb
  cases hwa : (klWeightVal35 (lo + a) x1 == 0) <;>
    simp only [hwa, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hfa
  cases hwb : (klWeightVal35 (lo + b) x1 == 0) <;>
    simp only [hwb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hfb
  simp only [Option.some.injEq] at hfa hfb
  have h0 := congrArg (fun v : Fin 2 → ZMod 35 ↦ (v 0).val) (hfa.trans hfb.symm)
  simp only [klCoord35, Matrix.cons_val_zero, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : lo + a < 35),
    Nat.mod_eq_of_lt (by omega : lo + b < 35)] at h0
  omega

private lemma suppChunks35_map_klCoord_nodup :
    (suppChunks35.flatten.map klCoord35).Nodup := by
  let x1s : List ℕ := [0, 2, 4, 5, 7, 9, 10, 14, 20, 22, 29, 32]
  have hx1s_nd : x1s.Nodup := by decide
  have hx1s_lt : ∀ x1 ∈ x1s, x1 < 35 := fun x1 hx1 ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : x1s.all (· < 35) = true) x1 hx1)
  have hgen (L : List ℕ) :
      (L.flatMap fun x1 ↦ [klRow35 x1 0 18, klRow35 x1 18 35]).flatten.map klCoord35 =
        L.flatMap fun x1 ↦
          (klRow35 x1 0 18).map klCoord35 ++ (klRow35 x1 18 35).map klCoord35 := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih]
  rw [show suppChunks35 = x1s.flatMap fun x1 ↦ [klRow35 x1 0 18, klRow35 x1 18 35] from rfl,
    hgen]
  refine nodup_flatMap_of_disjoint hx1s_nd ?_ ?_
  · intro x1 _
    rw [List.nodup_append]
    refine ⟨klRow35_map_klCoord_nodup x1 0 18 (by omega),
      klRow35_map_klCoord_nodup x1 18 35 le_rfl, ?_⟩
    intro v1 hv1 v2 hv2 heq
    simp only [List.mem_map] at hv1 hv2
    rcases hv1 with ⟨p1, hp1, rfl⟩
    rcases hv2 with ⟨p2, hp2, rfl⟩
    have h1 := mem_klRow35 hp1
    have h2 := mem_klRow35 hp2
    have h0 := congrArg (fun u : Fin 2 → ZMod 35 ↦ (u 0).val) heq
    simp only [klCoord35, Matrix.cons_val_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : p1.1 < 35),
      Nat.mod_eq_of_lt (by omega : p2.1 < 35)] at h0
    omega
  · intro x1 hx1 x1' hx1' v hv1 hv2
    simp only [List.mem_append, List.mem_map] at hv1 hv2
    rcases hv1 with ⟨p1, hp1, rfl⟩ | ⟨p1, hp1, rfl⟩ <;>
      rcases hv2 with ⟨p2, hp2, hveq⟩ | ⟨p2, hp2, hveq⟩
    all_goals
      have h1 := mem_klRow35 hp1
      have h2 := mem_klRow35 hp2
      have hv1eq := congrArg (fun u : Fin 2 → ZMod 35 ↦ (u 1).val) hveq
      simp only [klCoord35, Matrix.cons_val_one, Matrix.cons_val_fin_one, ZMod.val_natCast,
        h1.2.2, h2.2.2, Nat.mod_eq_of_lt (hx1s_lt x1 hx1),
        Nat.mod_eq_of_lt (hx1s_lt x1' hx1')] at hv1eq
      exact hv1eq.symm

/-- Expansion of `∑ x, klWeight x • F x` over `suppChunks35`. -/
lemma sum_klWeight_mul {M : Type*} [AddCommMonoid M] [Module ℤ M]
    (F : (Fin 2 → ZMod 35) → M) :
    (∑ x : Fin 2 → ZMod 35, klWeight x • F x) =
      (suppChunks35.map fun ch ↦
        (ch.map fun p ↦ (if p.2.2 then (1 : ℤ) else -1) • F (klCoord35 p)).sum).sum := by
  have h1 : (∑ x : Fin 2 → ZMod 35, klWeight x • F x) =
      ∑ x ∈ suppFinset35, klWeight x • F x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x _ hx
    simp only [suppFinset35, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    simp [hx]
  rw [h1, suppFinset35_eq_toFinset, list_sum_map_toFinset _ suppChunks35_map_klCoord_nodup,
    List.map_map]
  have hcongr : suppChunks35.flatten.map ((fun x ↦ klWeight x • F x) ∘ klCoord35) =
      suppChunks35.flatten.map fun p ↦ (if p.2.2 then (1 : ℤ) else -1) • F (klCoord35 p) := by
    refine List.map_congr_left fun p hp ↦ ?_
    obtain ⟨_, _, hw⟩ := mem_suppChunks35_spec hp
    simp [Function.comp_apply, hw]
  rw [hcongr, sum_flatten_map]

/-- Complex-valued expansion of `∑ x, klWeight x * F x` over `suppChunks35`. -/
lemma sum_klWeight_mul_complex (F : (Fin 2 → ZMod 35) → ℂ) :
    (∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) * F x) =
      (suppChunks35.map fun ch ↦
        (ch.map fun p ↦ (if p.2.2 then (1 : ℂ) else -1) * F (klCoord35 p)).sum).sum := by
  have h := sum_klWeight_mul (M := ℂ) F
  simp only [zsmul_eq_mul, Int.cast_ite, Int.cast_one, Int.cast_neg] at h
  exact h

/-- Vanishing of `torsionPeriodCocycle` at the identity matrix. -/
lemma torsionPeriodCocycle_one {N : ℕ} (x : Fin 2 → ZMod N) :
    TorsionEisenstein.torsionPeriodCocycle N 1 x = 0 := by
  rw [TorsionEisenstein.torsionPeriodCocycle_def, one_smul, inv_one,
    TorsionEisenstein.sl2Action_one, sub_self]

private lemma sl2Action_neg {N : ℕ} (γ : SL(2, ℤ)) (x : Fin 2 → ZMod N) :
    TorsionEisenstein.sl2Action γ (-x) = -TorsionEisenstein.sl2Action γ x := by
  rw [TorsionEisenstein.sl2Action_def, TorsionEisenstein.sl2Action_def, Matrix.mulVec_neg]

/-- Evenness of `torsionPeriodCocycle N γ` in the torsion point `x ≠ 0`. -/
lemma torsionPeriodCocycle_neg {N : ℕ} [NeZero N] (γ : SL(2, ℤ))
    {x : Fin 2 → ZMod N} (hx : x ≠ 0) :
    TorsionEisenstein.torsionPeriodCocycle N γ (-x) =
      TorsionEisenstein.torsionPeriodCocycle N γ x := by
  have hgen : ∀ δ ∈ Subgroup.closure
      ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)),
      ∀ y : Fin 2 → ZMod N, y ≠ 0 →
        TorsionEisenstein.torsionPeriodCocycle N δ (-y) =
          TorsionEisenstein.torsionPeriodCocycle N δ y := by
    intro δ hδ
    induction hδ using Subgroup.closure_induction with
    | mem d hd =>
      intro y hy
      have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      have hfrac_neg (z : ZMod N) :
          Int.fract ((((-z : ZMod N).val : ℝ) / N)) = Int.fract (-(((z.val : ℝ) / N))) := by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        have hlt := ZMod.val_lt z
        rcases Nat.eq_zero_or_pos z.val with hz | hp
        · have hz' : z = 0 := (ZMod.val_eq_zero _).mp hz
          simp [hz']
        · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hp
          have hnv : (-z : ZMod N).val = N - z.val := by
            rw [ZMod.neg_val]; simp [hz0]
          rw [hnv]
          have hsub : ((N - z.val : ℕ) : ℝ) / N = 1 - (z.val : ℝ) / N := by
            rw [Nat.cast_sub hlt.le]
            field_simp [hN0]
          have hpos : 0 < (z.val : ℝ) / N :=
            div_pos (by exact_mod_cast hp) (by exact_mod_cast NeZero.pos N)
          have hlt1 : (z.val : ℝ) / N < 1 :=
            (div_lt_one (by exact_mod_cast NeZero.pos N)).mpr (by exact_mod_cast hlt)
          rw [hsub, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
            Int.fract_neg (by rw [Int.fract_eq_self.mpr ⟨hpos.le, hlt1⟩]; exact hpos.ne'),
            Int.fract_eq_self.mpr ⟨hpos.le, hlt1⟩]
      have hpb_neg (k : ℕ) (z : ZMod N) :
          Real.periodicBernoulli k (((-z : ZMod N).val : ℝ) / N) =
            (-1) ^ k * Real.periodicBernoulli k ((z.val : ℝ) / N) := by
        rw [Real.periodicBernoulli_def, hfrac_neg, ← Real.periodicBernoulli_def]
        exact Real.periodicBernoulli_neg k ((z.val : ℝ) / N)
      rcases hd with rfl | rfl
      · rw [TorsionEisenstein.torsionPeriodCocycle_S hny,
          TorsionEisenstein.torsionPeriodCocycle_S hy]
        simp only [Pi.neg_apply, hpb_neg]
        push_cast
        ring
      · rw [TorsionEisenstein.torsionPeriodCocycle_T hny,
          TorsionEisenstein.torsionPeriodCocycle_T hy]
        simp only [Pi.neg_apply, hpb_neg]
        push_cast
        ring
    | one =>
      intro y _
      simp [torsionPeriodCocycle_one]
    | mul d₁ d₂ _ _ ih₁ ih₂ =>
      intro y hy
      have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      rw [TorsionEisenstein.torsionPeriodCocycle_mul hny d₁ d₂,
        TorsionEisenstein.torsionPeriodCocycle_mul hy d₁ d₂,
        ih₁ y hy, sl2Action_neg, ih₂ _ (TorsionEisenstein.sl2Action_ne_zero d₁⁻¹ hy)]
    | inv d _ ih =>
      intro y hy
      have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      have h0y := TorsionEisenstein.torsionPeriodCocycle_mul hy d⁻¹ d
      have h0ny := TorsionEisenstein.torsionPeriodCocycle_mul hny d⁻¹ d
      rw [inv_mul_cancel, torsionPeriodCocycle_one, inv_inv] at h0y h0ny
      have hdy := ih (TorsionEisenstein.sl2Action d y) (TorsionEisenstein.sl2Action_ne_zero d hy)
      rw [← sl2Action_neg] at hdy
      rw [hdy] at h0ny
      linear_combination h0ny.symm + h0y
  exact hgen γ (_root_.SpecialLinearGroup.SL2Z_generators ▸ Subgroup.mem_top γ) x hx

private lemma lookupBucket35_mem {e u : ℕ} {xs : List (ℕ × ℕ)}
    (h : lookupBucket35 e xs = some u) : (e, u) ∈ xs := by
  induction xs with
  | nil => simp [lookupBucket35] at h
  | cons a xs ih =>
    rcases a with ⟨e0, idx⟩
    dsimp [lookupBucket35] at h
    by_cases he : e == e0
    · simp only [he, ↓reduceIte, Option.some.injEq] at h
      have he' : e = e0 := beq_iff_eq.mp he
      simp [he', h]
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private lemma zipIdx_all_eq {L : List (ℕ × ℕ)} {next : ℕ}
    (h : (L.zipIdx next).all (fun ((_, u), idx) ↦ u == idx) = true)
    {e u : ℕ} (hu : (e, u) ∈ L) :
    next ≤ u ∧ u < next + L.length ∧ L[u - next]? = some (e, u) := by
  induction L generalizing next with
  | nil => cases hu
  | cons a L ih =>
    rcases a with ⟨e0, u0⟩
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hu0, hrest⟩
    rcases List.mem_cons.mp hu with h0 | hu'
    · rcases h0 with ⟨rfl, rfl⟩
      refine ⟨by omega, by simp; omega, by simp [hu0]⟩
    · obtain ⟨hle, hlt, hget⟩ := ih hrest hu'
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [show u - next = (u - (next + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact hget

private lemma bucketBounds35_le {L : List (List (ℕ × ℕ))} {next q e u : ℕ}
    (hb : bucketBounds35 next L = true) (hq : q < L.length) (hm : (e, u) ∈ L[q]) :
    next ≤ u := by
  induction L generalizing next q with
  | nil => cases hq
  | cons b rest ih =>
    simp only [bucketBounds35, Bool.and_eq_true] at hb
    cases q with
    | zero => exact (zipIdx_all_eq hb.1 hm).1
    | succ q' =>
      have := ih hb.2 (Nat.lt_of_succ_lt_succ hq) hm
      omega

private lemma bucketBounds35_unique {L : List (List (ℕ × ℕ))} {next : ℕ}
    (hb : bucketBounds35 next L = true)
    {q₁ q₂ e₁ e₂ u : ℕ} (hq₁ : q₁ < L.length) (hq₂ : q₂ < L.length)
    (h₁ : (e₁, u) ∈ L[q₁]) (h₂ : (e₂, u) ∈ L[q₂]) :
    q₁ = q₂ ∧ e₁ = e₂ := by
  induction L generalizing next q₁ q₂ with
  | nil => cases hq₁
  | cons b rest ih =>
    simp only [bucketBounds35, Bool.and_eq_true] at hb
    rcases hb with ⟨hb0, hbrest⟩
    cases q₁ with
    | zero =>
      obtain ⟨_, hlt1, hg1⟩ := zipIdx_all_eq hb0 h₁
      cases q₂ with
      | zero =>
        obtain ⟨_, _, hg2⟩ := zipIdx_all_eq hb0 h₂
        have heq := hg1.symm.trans hg2
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact ⟨rfl, heq.1⟩
      | succ q₂' =>
        have hge := bucketBounds35_le hbrest (Nat.lt_of_succ_lt_succ hq₂) h₂
        omega
    | succ q₁' =>
      cases q₂ with
      | zero =>
        obtain ⟨_, hlt2, _⟩ := zipIdx_all_eq hb0 h₂
        have hge := bucketBounds35_le hbrest (Nat.lt_of_succ_lt_succ hq₁) h₁
        omega
      | succ q₂' =>
        have res := ih hbrest (Nat.lt_of_succ_lt_succ hq₁) (Nat.lt_of_succ_lt_succ hq₂) h₁ h₂
        exact ⟨congrArg Nat.succ res.1, res.2⟩

private lemma minKey35_eq_of_cosetOpt35_eq {c₁ e₁ c₂ e₂ u : ℕ}
    (hc₁ : c₁ < 35) (he₁ : e₁ < 35) (hc₂ : c₂ < 35) (he₂ : e₂ < 35)
    (h₁ : cosetOpt35 c₁ e₁ = some u) (h₂ : cosetOpt35 c₂ e₂ = some u) :
    minKey35 c₁ e₁ = minKey35 c₂ e₂ := by
  have hk₁ : minKey35 c₁ e₁ < 1225 :=
    decide_eq_true_eq.mp (checkAllPairs35_spec minKey35_lt_1225 hc₁ he₁)
  have hk₂ : minKey35 c₂ e₂ < 1225 :=
    decide_eq_true_eq.mp (checkAllPairs35_spec minKey35_lt_1225 hc₂ he₂)
  have hq₁ : minKey35 c₁ e₁ / 35 < repBuckets35.length := by rw [repBuckets35_len]; omega
  have hq₂ : minKey35 c₂ e₂ / 35 < repBuckets35.length := by rw [repBuckets35_len]; omega
  simp only [cosetOpt35, getElem!_pos repBuckets35 (minKey35 c₁ e₁ / 35) hq₁] at h₁
  simp only [cosetOpt35, getElem!_pos repBuckets35 (minKey35 c₂ e₂ / 35) hq₂] at h₂
  obtain ⟨hq, hr⟩ := bucketBounds35_unique repBuckets35_bounds hq₁ hq₂
    (lookupBucket35_mem h₁) (lookupBucket35_mem h₂)
  omega

private lemma minKey35_witness {c e : ℕ} (hc : c < 35) (he : e < 35) :
    ∃ d ∈ dbarList35, minKey35 c e = ((d * c) % 35) * 35 + (d * e) % 35 := by
  let f : ℕ → ℕ := fun d ↦ ((d * c) % 35) * 35 + (d * e) % 35
  have hfold : ∀ (L : List ℕ) (acc : ℕ),
      (acc = 1225 ∨ ∃ d₀ ∈ dbarList35, acc = f d₀) →
      L ⊆ dbarList35 →
      (∃ x ∈ L, f x < 1225) ∨ (∃ d₀ ∈ dbarList35, acc = f d₀) →
      ∃ d ∈ dbarList35, L.foldl (fun best d ↦ if f d < best then f d else best) acc = f d := by
    intro L
    induction L with
    | nil =>
      intro acc _ _ hex
      rcases hex with ⟨_, hmem, _⟩ | ⟨d₀, hd₀, heq⟩
      · cases hmem
      · exact ⟨d₀, hd₀, heq⟩
    | cons a L ih =>
      intro acc hacc hsub hex
      have ha : a ∈ dbarList35 := hsub List.mem_cons_self
      have hsub' : L ⊆ dbarList35 := fun x hx ↦ hsub (List.mem_cons_of_mem a hx)
      dsimp only [List.foldl_cons]
      split_ifs with hlt
      · exact ih (f a) (Or.inr ⟨a, ha, rfl⟩) hsub' (Or.inr ⟨a, ha, rfl⟩)
      · have hex' : (∃ x ∈ L, f x < 1225) ∨ ∃ d₀ ∈ dbarList35, acc = f d₀ := by
          rcases hacc with rfl | ⟨d₀, hd₀, rfl⟩
          · rcases hex with ⟨x, hx, hfx⟩ | ⟨d₀, _, h1225⟩
            · rcases List.mem_cons.mp hx with rfl | hxL
              · exact absurd hfx hlt
              · exact Or.inl ⟨x, hxL, hfx⟩
            · dsimp [f] at h1225
              have := Nat.mod_lt (d₀ * c) (by decide : 0 < 35)
              have := Nat.mod_lt (d₀ * e) (by decide : 0 < 35)
              omega
          · exact Or.inr ⟨d₀, hd₀, rfl⟩
        exact ih acc hacc hsub' hex'
  refine hfold dbarList35 1225 (Or.inl rfl) (fun _ h ↦ h) (Or.inl ⟨1, by decide, ?_⟩)
  dsimp [f]
  rw [one_mul, one_mul, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt he]
  omega

private lemma dbar_sk_exists {c₁ e₁ c₂ e₂ : ℕ} (hc₁ : c₁ < 35) (he₁ : e₁ < 35)
    (hc₂ : c₂ < 35) (he₂ : e₂ < 35) (hmin : minKey35 c₁ e₁ = minKey35 c₂ e₂) :
    ∃ (s : Bool) (k : Fin 3),
      (c₁ : ZMod 35) =
        (if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ (k : ℕ) * (c₂ : ZMod 35) ∧
      (e₁ : ZMod 35) =
        (if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ (k : ℕ) * (e₂ : ZMod 35) := by
  obtain ⟨d₁, hd₁, h1⟩ := minKey35_witness hc₁ he₁
  obtain ⟨d₂, hd₂, h2⟩ := minKey35_witness hc₂ he₂
  rw [h1, h2] at hmin
  have := Nat.mod_lt (d₁ * e₁) (by decide : 0 < 35)
  have := Nat.mod_lt (d₂ * e₂) (by decide : 0 < 35)
  have hc_mod : (d₁ * c₁) % 35 = (d₂ * c₂) % 35 := by omega
  have he_mod : (d₁ * e₁) % 35 = (d₂ * e₂) % 35 := by omega
  have hc_z : (d₁ : ZMod 35) * (c₁ : ZMod 35) = (d₂ : ZMod 35) * (c₂ : ZMod 35) := by
    have := congrArg (Nat.cast : ℕ → ZMod 35) hc_mod
    simpa [ZMod.natCast_mod] using this
  have he_z : (d₁ : ZMod 35) * (e₁ : ZMod 35) = (d₂ : ZMod 35) * (e₂ : ZMod 35) := by
    have := congrArg (Nat.cast : ℕ → ZMod 35) he_mod
    simpa [ZMod.natCast_mod] using this
  have hd_ok := List.all_eq_true.mp dbar_group_ok d₁ hd₁
  simp only [Bool.and_eq_true] at hd_ok
  rcases hd_ok with ⟨hinv_ex, hpair⟩
  simp only [List.any_eq_true, beq_iff_eq] at hinv_ex
  obtain ⟨d₁i, _, hinv⟩ := hinv_ex
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hpair
  obtain ⟨s, _, k, hkmem, hsk⟩ := hpair d₂ hd₂
  have hklt : k < 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem; omega
  have hinv_z : (d₁i : ZMod 35) * (d₁ : ZMod 35) = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod 35) hinv
    simpa [ZMod.natCast_mod, mul_comm] using this
  have hsk_z : (d₁ : ZMod 35) *
      ((if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ k) = (d₂ : ZMod 35) := by
    have h' := congrArg (Nat.cast : ℕ → ZMod 35) hsk
    cases s <;> simpa [ZMod.natCast_mod, show (34 : ZMod 35) = -1 from rfl] using h'
  refine ⟨s, ⟨k, hklt⟩, ?_, ?_⟩
  · calc (c₁ : ZMod 35) = ((d₁i : ZMod 35) * (d₁ : ZMod 35)) * (c₁ : ZMod 35) := by
          rw [hinv_z, one_mul]
      _ = (d₁i : ZMod 35) * ((d₂ : ZMod 35) * (c₂ : ZMod 35)) := by rw [mul_assoc, hc_z]
      _ = ((d₁i : ZMod 35) * (d₁ : ZMod 35)) *
          ((if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ k) * (c₂ : ZMod 35) := by
          rw [← hsk_z]; ring
      _ = (if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ k * (c₂ : ZMod 35) := by
          rw [hinv_z, one_mul]
  · calc (e₁ : ZMod 35) = ((d₁i : ZMod 35) * (d₁ : ZMod 35)) * (e₁ : ZMod 35) := by
          rw [hinv_z, one_mul]
      _ = (d₁i : ZMod 35) * ((d₂ : ZMod 35) * (e₂ : ZMod 35)) := by rw [mul_assoc, he_z]
      _ = ((d₁i : ZMod 35) * (d₁ : ZMod 35)) *
          ((if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ k) * (e₂ : ZMod 35) := by
          rw [← hsk_z]; ring
      _ = (if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ k * (e₂ : ZMod 35) := by
          rw [hinv_z, one_mul]

private lemma gcd_bottom_row_of_SL2Z (γ : SL(2, ℤ)) :
    Nat.gcd (Nat.gcd ((γ 1 0 : ℤ) : ZMod 35).val ((γ 1 1 : ℤ) : ZMod 35).val) 35 = 1 := by
  let g := Nat.gcd (Nat.gcd ((γ 1 0 : ℤ) : ZMod 35).val ((γ 1 1 : ℤ) : ZMod 35).val) 35
  have hg35 : g ∣ 35 := Nat.gcd_dvd_right _ _
  have hgc : g ∣ ((γ 1 0 : ℤ) : ZMod 35).val :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hge : g ∣ ((γ 1 1 : ℤ) : ZMod 35).val :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hdet : ((γ.1 0 0 : ℤ) : ZMod 35) * ((γ.1 1 1 : ℤ) : ZMod 35) -
      ((γ.1 0 1 : ℤ) : ZMod 35) * ((γ.1 1 0 : ℤ) : ZMod 35) = 1 := by
    have h1 : (γ.1 0 0 : ℤ) * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
      have hdet' := γ.prop
      rw [Matrix.det_fin_two] at hdet'
      exact hdet'
    have h2 := congrArg (Int.cast : ℤ → ZMod 35) h1
    simpa using h2
  have hc_eq : ((γ.1 1 0 : ℤ) : ZMod 35) = (((γ.1 1 0 : ℤ) : ZMod 35).val : ZMod 35) := by simp
  have he_eq : ((γ.1 1 1 : ℤ) : ZMod 35) = (((γ.1 1 1 : ℤ) : ZMod 35).val : ZMod 35) := by simp
  have h00_eq : ((γ.1 0 0 : ℤ) : ZMod 35) = (((γ.1 0 0 : ℤ) : ZMod 35).val : ZMod 35) := by simp
  have h01_eq : ((γ.1 0 1 : ℤ) : ZMod 35) = (((γ.1 0 1 : ℤ) : ZMod 35).val : ZMod 35) := by simp
  rw [hc_eq, he_eq, h00_eq, h01_eq] at hdet
  have hdvd : ((35 : ℕ) : ℤ) ∣ (((γ.1 0 0 : ℤ) : ZMod 35).val : ℤ) *
      (((γ.1 1 1 : ℤ) : ZMod 35).val : ℤ) -
      (((γ.1 0 1 : ℤ) : ZMod 35).val : ℤ) * (((γ.1 1 0 : ℤ) : ZMod 35).val : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hdet, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hg_dvd_one : (g : ℤ) ∣ 1 := by
    have h1 : (1 : ℤ) =
        (((γ.1 0 0 : ℤ) : ZMod 35).val : ℤ) * (((γ.1 1 1 : ℤ) : ZMod 35).val : ℤ) -
        (((γ.1 0 1 : ℤ) : ZMod 35).val : ℤ) * (((γ.1 1 0 : ℤ) : ZMod 35).val : ℤ) -
        ((35 : ℕ) : ℤ) * k := by linarith
    rw [h1]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hge) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgc) _))
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hg35) _)
  exact Nat.dvd_one.mp (Int.natCast_dvd.mp hg_dvd_one)

private lemma all_of_batches {α : Type*} (L : List α) (p : α → Bool) (m b : ℕ)
    (hL : L.length = m * b) (hb : ∀ k < m, ((L.drop (k * b)).take b).all p = true)
    {u : ℕ} (hu : u < m * b) : p (L[u]'(by omega)) = true := by
  have hbpos : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
  have hk : u / b < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m b ▸ hu)
  have hall := List.all_eq_true.mp (hb (u / b) hk)
  have hlt_take : u % b < ((L.drop (u / b * b)).take b).length := by
    rw [List.length_take, List.length_drop, hL]
    have h1 : (u / b + 1) * b ≤ m * b := Nat.mul_le_mul_right b hk
    have h2 : u % b < b := Nat.mod_lt u hbpos
    have h3 : u / b * b + b = (u / b + 1) * b := by ring
    omega
  have hmem : L[u]'(by omega) ∈ (L.drop (u / b * b)).take b := by
    convert List.getElem_mem hlt_take using 1
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    exact (Nat.div_add_mod' u b).symm
  exact hall _ hmem

private lemma matRowValid35_spec {u : ℕ} (hu : u < 192) :
    matRowValid35 u (matList35[u]!) (stepSList35[u]!) (stepTList35[u]!) = true := by
  let L := (List.range 192).zip (matList35.zip (stepSList35.zip stepTList35))
  have hzip_len : L.length = 8 * 24 := by
    simp only [L, List.length_zip, List.length_range, lists35_len.1, lists35_len.2.2.1,
      lists35_len.2.2.2, min_self]
  have hvalid : ∀ k < 8,
      ((L.drop (k * 24)).take 24).all
        (fun (u', (m, (vS, vT))) ↦ matRowValid35 u' m vS vT) = true := by
    intro k hk
    interval_cases k
    · exact matList35_valid_0
    · exact matList35_valid_1
    · exact matList35_valid_2
    · exact matList35_valid_3
    · exact matList35_valid_4
    · exact matList35_valid_5
    · exact matList35_valid_6
    · exact matList35_valid_7
  have hres := all_of_batches L (fun (u', (m, (vS, vT))) ↦ matRowValid35 u' m vS vT)
    8 24 hzip_len hvalid hu
  have hLu : L[u]'(by rw [hzip_len]; exact hu) =
      (u, (matList35[u]!, (stepSList35[u]!, stepTList35[u]!))) := by
    simp only [L, List.getElem_zip, List.getElem_range]
    rw [getElem!_pos matList35 u (by rw [lists35_len.1]; exact hu),
      getElem!_pos stepSList35 u (by rw [lists35_len.2.2.1]; exact hu),
      getElem!_pos stepTList35 u (by rw [lists35_len.2.2.2]; exact hu)]
  rw [hLu] at hres
  exact hres

/-- Extracted arithmetic specification for row `u < 192` of the coset table. -/
lemma matList35_spec {u : ℕ} (hu : u < 192) :
    let m := matList35[u]!
    m.1 < 35 ∧ m.2.1 < 35 ∧ m.2.2.1 < 35 ∧ m.2.2.2 < 35 ∧
      (m.1 * m.2.2.2 + (35 - m.2.1) * m.2.2.1) % 35 = 1 ∧
      stepSList35[u]! < 192 ∧ stepTList35[u]! < 192 := by
  have hv := matRowValid35_spec hu
  simp only [matRowValid35, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hv
  rcases hv with ⟨ha, hb, hc, he, hd, _, _, _, hvS, hvT⟩
  exact ⟨ha, hb, hc, he, hd, hvS, hvT⟩

/-- Coboundary congruences modulo `117600` for coset `u < 192`. -/
lemma rowCheck35_mod_spec {u : ℕ} (hu : u < 192) :
    let m := matList35[u]!
    (sumS35 m.2.2.2 ((35 - m.2.1) % 35) ((35 - m.2.2.1) % 35) m.1 +
        (140 - alpList35[stepSList35[u]!]! + alpList35[u]!) * 840) % 117600 = 0 ∧
      (sumT35 ((35 - m.2.2.1) % 35) m.1 +
        (140 - alpList35[stepTList35[u]!]! + alpList35[u]!) * 840) % 117600 = 0 := by
  let L := matList35.zip (alpList35.zip (stepSList35.zip stepTList35))
  have hzip_len : L.length = 12 * 16 := by
    simp only [L, List.length_zip, lists35_len.1, lists35_len.2.1, lists35_len.2.2.1,
      lists35_len.2.2.2, min_self]
  have hok : ∀ k < 12,
      ((L.drop (k * 16)).take 16).all
        (fun (m, (au, (vS, vT))) ↦ rowCheck35 m au vS vT) = true := by
    intro k hk
    interval_cases k
    · exact ok35_0
    · exact ok35_1
    · exact ok35_2
    · exact ok35_3
    · exact ok35_4
    · exact ok35_5
    · exact ok35_6
    · exact ok35_7
    · exact ok35_8
    · exact ok35_9
    · exact ok35_10
    · exact ok35_11
  have hrc := all_of_batches L (fun (m, (au, (vS, vT))) ↦ rowCheck35 m au vS vT)
    12 16 hzip_len hok hu
  have hLu : L[u]'(by rw [hzip_len]; exact hu) =
      (matList35[u]!, (alpList35[u]!, (stepSList35[u]!, stepTList35[u]!))) := by
    simp only [L, List.getElem_zip]
    rw [getElem!_pos matList35 u (by rw [lists35_len.1]; exact hu),
      getElem!_pos alpList35 u (by rw [lists35_len.2.1]; exact hu),
      getElem!_pos stepSList35 u (by rw [lists35_len.2.2.1]; exact hu),
      getElem!_pos stepTList35 u (by rw [lists35_len.2.2.2]; exact hu)]
  rw [hLu] at hrc
  simp only [rowCheck35, Bool.and_eq_true, beq_iff_eq] at hrc
  exact hrc

private lemma cosetIdx35_lt (c e : ℕ) {u : ℕ} (hc : cosetOpt35 c e = some u)
    (hk : minKey35 c e < 1225) : u < 192 := by
  have hq : minKey35 c e / 35 < 35 := by omega
  have hlt : minKey35 c e / 35 < repBuckets35.length := by rw [repBuckets35_len]; exact hq
  simp only [cosetOpt35, getElem!_pos repBuckets35 (minKey35 c e / 35) hlt] at hc
  have hmem := lookupBucket35_mem hc
  have hall : repBuckets35.all (fun b ↦ b.all fun p ↦ p.2 < 192) = true := by decide
  rw [← list_all_flatten, List.all_eq_true] at hall
  have hmem_flat : (minKey35 c e % 35, u) ∈ repBuckets35.flatten :=
    List.mem_flatten.mpr ⟨repBuckets35[minKey35 c e / 35], List.getElem_mem hlt, hmem⟩
  simpa using hall _ hmem_flat

/-- Coset index `< 192` of `γ ∈ SL(2, ℤ)` modulo `35`. -/
noncomputable def cosetOfSL2Z (γ : SL(2, ℤ)) : ℕ :=
  (cosetOpt35 ((γ 1 0 : ℤ) : ZMod 35).val ((γ 1 1 : ℤ) : ZMod 35).val).get (by
    have hgcd := gcd_bottom_row_of_SL2Z γ
    have hok := checkAllPairs35_spec cosetOpt35_some_of_coprime
      ((γ 1 0 : ℤ) : ZMod 35).val_lt ((γ 1 1 : ℤ) : ZMod 35).val_lt
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hgcd, not_true_eq_false, false_or] at hok
    exact hok)

private lemma cosetOfSL2Z_spec (γ : SL(2, ℤ)) :
    cosetOpt35 ((γ 1 0 : ℤ) : ZMod 35).val ((γ 1 1 : ℤ) : ZMod 35).val =
      some (cosetOfSL2Z γ) ∧ cosetOfSL2Z γ < 192 := by
  have hEq : cosetOpt35 ((γ 1 0 : ℤ) : ZMod 35).val ((γ 1 1 : ℤ) : ZMod 35).val =
      some (cosetOfSL2Z γ) := (Option.some_get _).symm
  have hk : minKey35 ((γ 1 0 : ℤ) : ZMod 35).val ((γ 1 1 : ℤ) : ZMod 35).val < 1225 :=
    decide_eq_true_eq.mp (checkAllPairs35_spec minKey35_lt_1225
      ((γ 1 0 : ℤ) : ZMod 35).val_lt ((γ 1 1 : ℤ) : ZMod 35).val_lt)
  exact ⟨hEq, cosetIdx35_lt _ _ hEq hk⟩

/-- Upper bound `< 192` for `cosetOfSL2Z γ`. -/
lemma cosetOfSL2Z_lt (γ : SL(2, ℤ)) : cosetOfSL2Z γ < 192 :=
  (cosetOfSL2Z_spec γ).2

/-- The identity matrix lies in coset `0`. -/
lemma cosetOfSL2Z_one : cosetOfSL2Z 1 = 0 := by
  have ⟨h, _⟩ := cosetOfSL2Z_spec 1
  have h01 : cosetOpt35 0 1 = some 0 := by decide
  rw [show (((1 : SL(2, ℤ)) 1 0 : ℤ) : ZMod 35).val = 0 from rfl,
    show (((1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod 35).val = 1 from rfl, h01, Option.some.injEq] at h
  exact h.symm

/-- Coset lookup for matrices with bottom row congruent to `(0, 1)` modulo `35`. -/
lemma cosetOfSL2Z_eq_zero_of_bottom {γ : SL(2, ℤ)}
    (hc : ((γ 1 0 : ℤ) : ZMod 35) = 0) (he : ((γ 1 1 : ℤ) : ZMod 35) = 1) :
    cosetOfSL2Z γ = 0 := by
  obtain ⟨h, _⟩ := cosetOfSL2Z_spec γ
  have h01 : cosetOpt35 0 1 = some 0 := by decide
  rw [hc, he, ZMod.val_zero, show (1 : ZMod 35).val = 1 from rfl, h01, Option.some.injEq] at h
  exact h.symm

private lemma minKey35_dbar_mul {c e : ZMod 35} (d : ZMod 35)
    (hd : d.val ∈ ([1, 11, 16, 19, 24, 34] : List ℕ)) :
    minKey35 (d * c).val (d * e).val = minKey35 c.val e.val := by
  have hvc : (d * c).val = (d.val * c.val) % 35 := by rw [ZMod.val_mul]
  have hve : (d * e).val = (d.val * e.val) % 35 := by rw [ZMod.val_mul]
  rw [hvc, hve]
  have hc' := c.val_lt
  have he' := e.val_lt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h <;> rw [h]
  · simp [Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt he']
  · exact beq_iff_eq.mp (checkAllPairs35_spec minKey35_dbar_1 hc' he')
  · have h1 := beq_iff_eq.mp (checkAllPairs35_spec minKey35_dbar_1 hc' he')
    have h2 := beq_iff_eq.mp (checkAllPairs35_spec minKey35_dbar_1
      (Nat.mod_lt (11 * c.val) (by decide)) (Nat.mod_lt (11 * e.val) (by decide)))
    have hc16 : (16 * c.val) % 35 = (11 * ((11 * c.val) % 35)) % 35 := by
      rw [Nat.mul_mod_mod]; omega
    have he16 : (16 * e.val) % 35 = (11 * ((11 * e.val) % 35)) % 35 := by
      rw [Nat.mul_mod_mod]; omega
    rw [hc16, he16, h2, h1]
  · exact beq_iff_eq.mp (checkAllPairs35_spec minKey35_dbar_2 hc' he')
  · have h1 := beq_iff_eq.mp (checkAllPairs35_spec minKey35_dbar_3 hc' he')
    have h2 := beq_iff_eq.mp (checkAllPairs35_spec minKey35_dbar_1
      (Nat.mod_lt (34 * c.val) (by decide)) (Nat.mod_lt (34 * e.val) (by decide)))
    have hc24 : (24 * c.val) % 35 = (11 * ((34 * c.val) % 35)) % 35 := by
      rw [Nat.mul_mod_mod]; omega
    have he24 : (24 * e.val) % 35 = (11 * ((34 * e.val) % 35)) % 35 := by
      rw [Nat.mul_mod_mod]; omega
    rw [hc24, he24, h2, h1]
  · exact beq_iff_eq.mp (checkAllPairs35_spec minKey35_dbar_3 hc' he')

private lemma cosetOpt35_dbar_mul {c e : ZMod 35} (d : ZMod 35)
    (hd : d.val ∈ ([1, 11, 16, 19, 24, 34] : List ℕ)) :
    cosetOpt35 (d * c).val (d * e).val = cosetOpt35 c.val e.val := by
  simp only [cosetOpt35, minKey35_dbar_mul d hd]

/-- Scaling relation between the bottom row of `γ` and its coset representative `matList35[u]!`. -/
lemma coset_dbar_witness (γ : SL(2, ℤ)) :
    let u := cosetOfSL2Z γ
    let m := matList35[u]!
    ∃ (s : Bool) (k : Fin 3),
      ((γ 1 0 : ℤ) : ZMod 35) =
        ((if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ (k : ℕ)) * (m.2.2.1 : ZMod 35) ∧
      ((γ 1 1 : ℤ) : ZMod 35) =
        ((if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ (k : ℕ)) * (m.2.2.2 : ZMod 35) := by
  obtain ⟨hγ, hu⟩ := cosetOfSL2Z_spec γ
  have hv := matRowValid35_spec hu
  simp only [matRowValid35, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hv
  rcases hv with ⟨_, _, hc, he, _, hce, _, _, _, _⟩
  have hmin := minKey35_eq_of_cosetOpt35_eq ((γ 1 0 : ℤ) : ZMod 35).val_lt
    ((γ 1 1 : ℤ) : ZMod 35).val_lt hc he hγ hce
  obtain ⟨s, k, h1, h2⟩ := dbar_sk_exists ((γ 1 0 : ℤ) : ZMod 35).val_lt
    ((γ 1 1 : ℤ) : ZMod 35).val_lt hc he hmin
  refine ⟨s, k, ?_, ?_⟩
  · simpa using h1
  · simpa using h2

/-- Right-multiplication transition for `S` matches `stepSList35`. -/
lemma cosetOfSL2Z_S (γ : SL(2, ℤ)) :
    cosetOfSL2Z (γ * ModularGroup.S) = stepSList35[cosetOfSL2Z γ]! := by
  obtain ⟨_, hu⟩ := cosetOfSL2Z_spec γ
  obtain ⟨hγS, _⟩ := cosetOfSL2Z_spec (γ * ModularGroup.S)
  have hv := matRowValid35_spec hu
  simp only [matRowValid35, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hv
  rcases hv with ⟨_, _, hc, he, _, _, hvS, _, _, _⟩
  obtain ⟨s, k, hck, hek⟩ := coset_dbar_witness γ
  let dsk : ZMod 35 := (if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ (k : ℕ)
  have hdsk : dsk.val ∈ ([1, 11, 16, 19, 24, 34] : List ℕ) := by
    dsimp [dsk]; cases s <;> fin_cases k <;> decide
  have hcS : (((γ * ModularGroup.S) 1 0 : ℤ) : ZMod 35) =
      dsk * (matList35[cosetOfSL2Z γ]!.2.2.2 : ZMod 35) := by
    rw [← hek]
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply,
      Fin.sum_univ_two]
  have heS : (((γ * ModularGroup.S) 1 1 : ℤ) : ZMod 35) =
      dsk * (-(matList35[cosetOfSL2Z γ]!.2.2.1 : ZMod 35)) := by
    rw [mul_neg, ← hck]
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply,
      Fin.sum_univ_two]
  rw [hcS, heS, cosetOpt35_dbar_mul dsk hdsk, ZMod.val_natCast, Nat.mod_eq_of_lt he,
    zmod35_neg_val, ZMod.val_natCast, Nat.mod_eq_of_lt hc, hvS, Option.some.injEq] at hγS
  exact hγS.symm

/-- Right-multiplication transition for `T` matches `stepTList35`. -/
lemma cosetOfSL2Z_T (γ : SL(2, ℤ)) :
    cosetOfSL2Z (γ * ModularGroup.T) = stepTList35[cosetOfSL2Z γ]! := by
  obtain ⟨_, hu⟩ := cosetOfSL2Z_spec γ
  obtain ⟨hγT, _⟩ := cosetOfSL2Z_spec (γ * ModularGroup.T)
  have hv := matRowValid35_spec hu
  simp only [matRowValid35, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hv
  rcases hv with ⟨_, _, hc, _, _, _, _, hvT, _, _⟩
  obtain ⟨s, k, hck, hek⟩ := coset_dbar_witness γ
  let dsk : ZMod 35 := (if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ (k : ℕ)
  have hdsk : dsk.val ∈ ([1, 11, 16, 19, 24, 34] : List ℕ) := by
    dsimp [dsk]; cases s <;> fin_cases k <;> decide
  have hcT : (((γ * ModularGroup.T) 1 0 : ℤ) : ZMod 35) =
      dsk * (matList35[cosetOfSL2Z γ]!.2.2.1 : ZMod 35) := by
    rw [← hck]
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T, Matrix.mul_apply,
      Fin.sum_univ_two]
  have heT : (((γ * ModularGroup.T) 1 1 : ℤ) : ZMod 35) =
      dsk * ((matList35[cosetOfSL2Z γ]!.2.2.1 : ZMod 35) +
        (matList35[cosetOfSL2Z γ]!.2.2.2 : ZMod 35)) := by
    rw [mul_add, ← hck, ← hek]
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hsum_val : ((matList35[cosetOfSL2Z γ]!.2.2.1 : ZMod 35) +
      (matList35[cosetOfSL2Z γ]!.2.2.2 : ZMod 35)).val =
      (matList35[cosetOfSL2Z γ]!.2.2.1 + matList35[cosetOfSL2Z γ]!.2.2.2) % 35 := by
    rw [← Nat.cast_add, ZMod.val_natCast]
  rw [hcT, heT, cosetOpt35_dbar_mul dsk hdsk, ZMod.val_natCast, Nat.mod_eq_of_lt hc,
    hsum_val, hvT, Option.some.injEq] at hγT
  exact hγT.symm

end Papers.arxiv_2502_04084.KL35
