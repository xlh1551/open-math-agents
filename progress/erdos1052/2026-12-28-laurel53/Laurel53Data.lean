import Lavender53Eleven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- Each bucket contains the table keys with 6·37·i ≤ q < 6·37·(i+1). -/
def lrsData : List (List ℕ) := [
  [7, 13, 31, 37, 43, 61, 67, 73, 103, 127, 151, 157, 181, 211],
  [223, 241, 271, 307, 313, 373, 421, 433],
  [487, 541, 571, 577, 601, 607, 613, 631],
  [727, 823, 853, 883],
  [937, 967, 991, 1021, 1063, 1087],
  [1117, 1153, 1201, 1213, 1231, 1291],
  [1447, 1453, 1483],
  [1627, 1663, 1693, 1741],
  [1777, 1783, 1801, 1873, 1933, 1951],
  [2053, 2113, 2143],
  [2287, 2293, 2311],
  [2503, 2617],
  [2677, 2683],
  [2887, 2953, 3001],
  [3121, 3181, 3253, 3301],
  [3343, 3373, 3391, 3457, 3463],
  [3583],
  [3793, 3847, 3967],
  [4003, 4027, 4153],
  [4297, 4327, 4423],
  [4513, 4567, 4597, 4621],
  [4663, 4831, 4861],
  [4903, 4957, 5023],
  [5167, 5233, 5323],
  [5503],
  [5623, 5641, 5737],
  [5791, 5851],
  [],
  [6277, 6343, 6361],
  [6571],
  [6733, 6781, 6793, 6823],
  [6907, 6967],
  [7207],
  [],
  [7573, 7591, 7621],
  [7873, 7927, 7933, 7963],
  [7993, 8017, 8053, 8161, 8167, 8191],
  [8287, 8431],
  [8581],
  [],
  [9043],
  [9133, 9151, 9157, 9241, 9283],
  [9343, 9397],
  [9547, 9631, 9661, 9697, 9721, 9733],
  [9781, 9811],
  [10111, 10177],
  [10267, 10333],
  [],
  [10663, 10711, 10867],
  [],
  [11173, 11257],
  [11437],
  [11551, 11593, 11617, 11701],
  [11863, 11923, 11941],
  [12007],
  [],
  [12487, 12553, 12583, 12613],
  [12721],
  [],
  [13183],
  [13537],
  [13567],
  [13831, 13873, 13903, 13933],
  []]

def lrsBucket (i : ℕ) : List ℕ := (lrsData[i]?).getD []
def lrsKeys : List ℕ := (List.range 64).flatMap lrsBucket

/-- Use the checked integer product directly during the divisor tests. -/
def lrsP : ℕ :=
  0x2fb4f684cce3f49c47d2d7f140ba71a08eddb3a53d58d362ec31ee1a4a6beb9842f404d9e9f4418f99a2ed772f4fb7add01b1aa9ceb5e412fc87839d67b26bf93ae8421389dffa5131a4e099bfb2a7aee33df6eae3cd85eba6c9aaa1ca6d53e677b22a1da992315f96432c3eed09c7f536d7da6e64f8f4d52a9970ea7e3188c0bbf2e7b053f47bbf3c19d654243353a4ae69560352113412b952ac4abde55b8e34e29afda0343bfb872f434ad02da7bc621f4eaf67df148250e0ce8b2996d87e3f09d1d338e15afb44ee17c4af95534cef1149738f466286988cf77a92d5397282513381119bf400aa06f792fb757e6bf3155bf2c80ff19cb281d3222d643284aef420affbb5

def lrsA : ℕ := 2*11*17*19*53*79
def lrsB : ℕ := lrsP * lrsA^13

theorem lrs_size : lrsKeys.length = 183 := by decide +kernel

theorem lrs_prod : lrsKeys.prod = lrsP := by decide +kernel

theorem lrs_nonzero : lrsB ≠ 0 := by decide +kernel

theorem lrs_dvd {p : ℕ} (hit : p ∈ lrsKeys) : p ∣ lrsP := by
  have aux (L : List ℕ) (h : p ∈ L) : p ∣ L.prod := by
    induction L with
    | nil => simp at h
    | cons q L ih =>
      rw [List.prod_cons]
      rcases List.mem_cons.mp h with e|m
      · rw [e]; exact dvd_mul_right _ _
      exact dvd_mul_of_dvd_right (ih m) _
  rw [←lrs_prod]
  exact aux _ hit

#print axioms lrs_size
#print axioms lrs_prod
#print axioms lrs_nonzero
#print axioms lrs_dvd

end FiveSeedForest
