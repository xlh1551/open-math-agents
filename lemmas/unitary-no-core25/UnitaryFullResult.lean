import UnitaryFullBatch0
import UnitaryFullBatch1
import UnitaryFullBatch2
import UnitaryFullBatch3
import UnitaryFullBatch4
import UnitaryFullBatch5
import UnitaryFullBatch6
import UnitaryFullBatch7
import UnitaryFullBatch8
import UnitaryFullBatch9
import UnitaryFullBatch10
import UnitaryFullBatch11
import UnitaryFullBatch12
import UnitaryFullBatch13
import UnitaryFullBatch14
import UnitaryFullBatch15
import UnitaryFullBatch16
import UnitaryFullBatch17
import UnitaryFullBatch18
import UnitaryFullBatch19
import UnitaryFullBatch20
import UnitaryFullBatch21
import UnitaryFullBatch22
import UnitaryFullBatch23
import UnitaryFullBatch24
import UnitaryFullBatch25
import UnitaryFullBatch26
import UnitaryFullBatch27
import UnitaryFullBatch28
import UnitaryFullBatch29
import UnitaryFullBatch30
import UnitaryJointConsequences
namespace UnitaryJoint.Full
open UnitaryJoint
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
private theorem glue0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [45841,31231,22921,157,73,61,37,31,3,7,13,19,79] [366727,131071,9343,8191,5023,1951,487,313,127,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact c9 C (incl hs h (by decide))
  · exact c10 C (excl hs h)
private theorem glue1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [45841,31231,22921,157,73,61,37,31,3,7,13,19,79] [131071,9343,8191,5023,1951,487,313,127,5] 262145) : False := by
  by_cases h : 366727 ∈ P
  · exact c8 C (incl hs h (by decide))
  · exact glue0 C (excl hs h)
private theorem glue2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [45841,31231,22921,157,73,61,37,31,3,7,13,19,79] [131071,9343,8191,5023,1951,487,313,127,5] 131073) : False := by
  exact glue1 C (extend (F := [3,13]) C hs (by decide +kernel))
private theorem glue3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [45841,31231,22921,157,73,61,37,31,3,7,13,19,79] [131071,9343,8191,5023,1951,487,313,127,5] 65537) : False := by
  exact glue2 C (extend (F := [3,17]) C hs (by decide +kernel))
private theorem glue4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [45841,31231,22921,157,73,61,37,31,3,7,13,19,79] [9343,8191,5023,1951,487,313,127,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact c7 C (incl hs h (by decide))
  · exact glue3 C (excl hs h)
private theorem glue5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [45841,31231,22921,157,73,61,37,31,3,7,13,19,79] [9343,8191,5023,1951,487,313,127,5] 32769) : False := by
  exact glue4 C (extend (F := [3,7]) C hs (by decide +kernel))
private theorem glue6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31231,22921,157,73,61,37,31,3,7,13,19,79] [9343,8191,5023,1951,487,313,127,5] 32769) : False := by
  by_cases h : 45841 ∈ P
  · exact glue5 C (incl hs h (by decide))
  · exact c11 C (excl hs h)
private theorem glue7 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31231,22921,157,73,61,37,31,3,7,13,19,79] [9343,8191,5023,1951,487,313,127,5] 16385) : False := by
  exact glue6 C (extend (F := [7]) C hs (by decide +kernel))
private theorem glue8 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [22921,157,73,61,37,31,3,7,13,19,79] [9343,8191,5023,1951,487,313,127,5] 16385) : False := by
  by_cases h : 31231 ∈ P
  · exact glue7 C (incl hs h (by decide))
  · exact c12 C (excl hs h)
private theorem glue9 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [9343,8191,5023,1951,487,313,127,5] 16385) : False := by
  by_cases h : 22921 ∈ P
  · exact glue8 C (incl hs h (by decide))
  · exact c13 C (excl hs h)
private theorem glue10 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [9343,8191,5023,1951,487,313,127,5] 8193) : False := by
  exact glue9 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue11 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [8191,5023,1951,487,313,127,5] 8193) : False := by
  by_cases h : 9343 ∈ P
  · exact c6 C (incl hs h (by decide))
  · exact glue10 C (excl hs h)
private theorem glue12 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [8191,5023,1951,487,313,127,5] 4097) : False := by
  exact glue11 C (extend (F := [3,37]) C hs (by decide +kernel))
private theorem glue13 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [5023,1951,487,313,127,5] 4097) : False := by
  by_cases h : 8191 ∈ P
  · exact c5 C (incl hs h (by decide))
  · exact glue12 C (excl hs h)
private theorem glue14 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [1951,487,313,127,5] 4097) : False := by
  by_cases h : 5023 ∈ P
  · exact c4 C (incl hs h (by decide))
  · exact glue13 C (excl hs h)
private theorem glue15 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [1951,487,313,127,5] 2049) : False := by
  exact glue14 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue16 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [1951,487,313,127,5] 1025) : False := by
  exact glue15 C (extend (F := [3,5,23]) C hs (by decide +kernel))
private theorem glue17 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [487,313,127,5] 1025) : False := by
  by_cases h : 1951 ∈ P
  · exact c3 C (incl hs h (by decide))
  · exact glue16 C (excl hs h)
private theorem glue18 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [487,313,127,5] 513) : False := by
  exact glue17 C (extend (F := [3,11]) C hs (by decide +kernel))
private theorem glue19 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [487,313,127,5] 257) : False := by
  exact glue18 C (extend (F := [3,7]) C hs (by decide +kernel))
private theorem glue20 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [313,127,5] 257) : False := by
  by_cases h : 487 ∈ P
  · exact c2 C (incl hs h (by decide))
  · exact glue19 C (excl hs h)
private theorem glue21 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [127,5] 257) : False := by
  by_cases h : 313 ∈ P
  · exact c1 C (incl hs h (by decide))
  · exact glue20 C (excl hs h)
private theorem glue22 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,73,61,37,31,3,7,13,19,79] [127,5] 129) : False := by
  exact glue21 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue23 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [73,61,37,31,3,7,13,19,79] [127,5] 129) : False := by
  by_cases h : 157 ∈ P
  · exact glue22 C (incl hs h (by decide))
  · exact c14 C (excl hs h)
private theorem glue24 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [73,61,37,31,3,7,13,19,79] [127,5] 65) : False := by
  exact glue23 C (extend (F := [11]) C hs (by decide +kernel))
private theorem glue25 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [73,61,37,31,3,7,13,19,79] [5] 65) : False := by
  by_cases h : 127 ∈ P
  · exact c0 C (incl hs h (by decide))
  · exact glue24 C (excl hs h)
private theorem glue26 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [82018303,67108351,16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 268435457) : False := by
  by_cases h : 307945471 ∈ P
  · exact c26 C (incl hs h (by decide))
  · exact c27 C (excl hs h)
private theorem glue27 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [82018303,67108351,16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 134217729) : False := by
  exact glue26 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue28 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [82018303,67108351,16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 67108865) : False := by
  exact glue27 C (extend (F := [3,7,19,31,163]) C hs (by decide +kernel))
private theorem glue29 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [82018303,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 134217729) : False := by
  by_cases h : 164016583 ∈ P
  · exact c28 C (incl hs h (by decide))
  · exact c29 C (excl hs h)
private theorem glue30 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [82018303,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 67108865) : False := by
  exact glue29 C (extend (F := [3,7,19,31,163]) C hs (by decide +kernel))
private theorem glue31 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 67108865) : False := by
  by_cases h : 82018303 ∈ P
  · exact glue28 C (incl hs h (by decide))
  · exact glue30 C (excl hs h)
private theorem glue32 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 33554433) : False := by
  exact glue31 C (extend (F := [3,5,11,251]) C hs (by decide +kernel))
private theorem glue33 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 33554433) : False := by
  by_cases h : 67108351 ∈ P
  · exact glue32 C (incl hs h (by decide))
  · exact c30 C (excl hs h)
private theorem glue34 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 16777217) : False := by
  exact glue33 C (extend (F := [3,5,7,31]) C hs (by decide +kernel))
private theorem glue35 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  exact glue34 C (extend (F := [3,71,1531]) C hs (by decide +kernel))
private theorem glue36 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [11967743,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  by_cases h : 16777183 ∈ P
  · exact glue35 C (incl hs h (by decide))
  · exact c31 C (excl hs h)
private theorem glue37 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,14434943,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [11967743,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 67108865) : False := by
  by_cases h : 82018303 ∈ P
  · exact c32 C (incl hs h (by decide))
  · exact c33 C (excl hs h)
private theorem glue38 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,14434943,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [11967743,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 33554433) : False := by
  exact glue37 C (extend (F := [3,5,11,239]) C hs (by decide +kernel))
private theorem glue39 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,14434943,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [11967743,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 33554433) : False := by
  by_cases h : 67108351 ∈ P
  · exact glue38 C (incl hs h (by decide))
  · exact c34 C (excl hs h)
private theorem glue40 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,14434943,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [11967743,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 16777217) : False := by
  exact glue39 C (extend (F := [3,5,31,139]) C hs (by decide +kernel))
private theorem glue41 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,14434943,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [11967743,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  exact glue40 C (extend (F := [3,71,1531]) C hs (by decide +kernel))
private theorem glue42 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [14434943,524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [11967743,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  by_cases h : 16777183 ∈ P
  · exact glue41 C (incl hs h (by decide))
  · exact c35 C (excl hs h)
private theorem glue43 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15378431,14434943,11967743,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  by_cases h : 16777183 ∈ P
  · exact c37 C (incl hs h (by decide))
  · exact c38 C (excl hs h)
private theorem glue44 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [14434943,11967743,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  by_cases h : 15378431 ∈ P
  · exact c36 C (incl hs h (by decide))
  · exact glue43 C (excl hs h)
private theorem glue45 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [11967743,4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  by_cases h : 14434943 ∈ P
  · exact glue42 C (incl hs h (by decide))
  · exact glue44 C (excl hs h)
private theorem glue46 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  by_cases h : 11967743 ∈ P
  · exact glue36 C (incl hs h (by decide))
  · exact glue45 C (excl hs h)
private theorem glue47 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 4194305) : False := by
  exact glue46 C (extend (F := [3,5,11,13,23,47,107,1609,1873]) C hs (by decide +kernel))
private theorem glue48 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 4194305) : False := by
  by_cases h : 4811647 ∈ P
  · exact c25 C (incl hs h (by decide))
  · exact glue47 C (excl hs h)
private theorem glue49 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 2097153) : False := by
  exact glue48 C (extend (F := [3,5,7,11,13,61]) C hs (by decide +kernel))
private theorem glue50 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact c24 C (incl hs h (by decide))
  · exact glue49 C (excl hs h)
private theorem glue51 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c23 C (incl hs h (by decide))
  · exact glue50 C (excl hs h)
private theorem glue52 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1994623,1048573,1048447,262111,75181,20023,16381,9397,73,5] 1048577) : False := by
  exact glue51 C (extend (F := [3,5,7,11,23,71,211,241,659]) C hs (by decide +kernel))
private theorem glue53 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,1048447,262111,75181,20023,16381,9397,73,5] 1048577) : False := by
  by_cases h : 1994623 ∈ P
  · exact c22 C (incl hs h (by decide))
  · exact glue52 C (excl hs h)
private theorem glue54 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,1048447,262111,75181,20023,16381,9397,73,5] 524289) : False := by
  exact glue53 C (extend (F := [3,13]) C hs (by decide +kernel))
private theorem glue55 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,75181,20023,16381,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact c21 C (incl hs h (by decide))
  · exact glue54 C (excl hs h)
private theorem glue56 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,75181,20023,16381,9397,73,5] 524289) : False := by
  by_cases h : 1048447 ∈ P
  · exact c20 C (incl hs h (by decide))
  · exact glue55 C (excl hs h)
private theorem glue57 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,75181,20023,16381,9397,73,5] 262145) : False := by
  exact glue56 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue58 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [12581357,4811647,4194271,524287,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  by_cases h : 14434943 ∈ P
  · exact c42 C (incl hs h (by decide))
  · exact c43 C (excl hs h)
private theorem glue59 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,524287,262111,75181,20023,16381,9397,73,5] 8388609) : False := by
  by_cases h : 12581357 ∈ P
  · exact c41 C (incl hs h (by decide))
  · exact glue58 C (excl hs h)
private theorem glue60 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811647,4194271,524287,262111,75181,20023,16381,9397,73,5] 4194305) : False := by
  exact glue59 C (extend (F := [3,5,11,47,107,1873]) C hs (by decide +kernel))
private theorem glue61 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,524287,262111,75181,20023,16381,9397,73,5] 4194305) : False := by
  by_cases h : 4811647 ∈ P
  · exact c40 C (incl hs h (by decide))
  · exact glue60 C (excl hs h)
private theorem glue62 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,524287,262111,75181,20023,16381,9397,73,5] 2097153) : False := by
  exact glue61 C (extend (F := [3,5,11,13]) C hs (by decide +kernel))
private theorem glue63 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,75181,20023,16381,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact c39 C (incl hs h (by decide))
  · exact glue62 C (excl hs h)
private theorem glue64 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,75181,20023,16381,9397,73,5] 1048577) : False := by
  exact glue63 C (extend (F := [3,5,7,71,211,241,659]) C hs (by decide +kernel))
private theorem glue65 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,524287,262111,75181,20023,16381,9397,73,5] 4194305) : False := by
  by_cases h : 4811647 ∈ P
  · exact c44 C (incl hs h (by decide))
  · exact c45 C (excl hs h)
private theorem glue66 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,524287,262111,75181,20023,16381,9397,73,5] 2097153) : False := by
  exact glue65 C (extend (F := [3,5,13]) C hs (by decide +kernel))
private theorem glue67 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,524287,262111,75181,20023,16381,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact glue66 C (incl hs h (by decide))
  · exact c46 C (excl hs h)
private theorem glue68 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,524287,262111,75181,20023,16381,9397,73,5] 1048577) : False := by
  exact glue67 C (extend (F := [3,5,7,71,211,241,659]) C hs (by decide +kernel))
private theorem glue69 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1994623,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,75181,20023,16381,9397,73,5] 1048577) : False := by
  by_cases h : 2096893 ∈ P
  · exact glue64 C (incl hs h (by decide))
  · exact glue68 C (excl hs h)
private theorem glue70 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2096893,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1994623,524287,262111,75181,20023,16381,9397,73,5] 4194305) : False := by
  by_cases h : 4811647 ∈ P
  · exact c47 C (incl hs h (by decide))
  · exact c48 C (excl hs h)
private theorem glue71 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2096893,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1994623,524287,262111,75181,20023,16381,9397,73,5] 2097153) : False := by
  exact glue70 C (extend (F := [3,5,13]) C hs (by decide +kernel))
private theorem glue72 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1994623,524287,262111,75181,20023,16381,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact glue71 C (incl hs h (by decide))
  · exact c49 C (excl hs h)
private theorem glue73 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1994623,524287,262111,75181,20023,16381,9397,73,5] 1048577) : False := by
  exact glue72 C (extend (F := [3,5,7,11,71,211,241,659]) C hs (by decide +kernel))
private theorem glue74 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1994623,524287,262111,75181,20023,16381,9397,73,5] 1048577) : False := by
  by_cases h : 2096893 ∈ P
  · exact glue73 C (incl hs h (by decide))
  · exact c50 C (excl hs h)
private theorem glue75 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,75181,20023,16381,9397,73,5] 1048577) : False := by
  by_cases h : 1994623 ∈ P
  · exact glue69 C (incl hs h (by decide))
  · exact glue74 C (excl hs h)
private theorem glue76 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,75181,20023,16381,9397,73,5] 524289) : False := by
  exact glue75 C (extend (F := [3,13]) C hs (by decide +kernel))
private theorem glue77 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,75181,20023,16381,9397,73,5] 524289) : False := by
  by_cases h : 1048447 ∈ P
  · exact glue76 C (incl hs h (by decide))
  · exact c51 C (excl hs h)
private theorem glue78 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,75181,20023,16381,9397,73,5] 262145) : False := by
  exact glue77 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue79 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,75181,20023,16381,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue57 C (incl hs h (by decide))
  · exact glue78 C (excl hs h)
private theorem glue80 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,75181,20023,16381,9397,73,5] 131073) : False := by
  exact glue79 C (extend (F := [3,11]) C hs (by decide +kernel))
private theorem glue81 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,20023,16381,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact c19 C (incl hs h (by decide))
  · exact glue80 C (excl hs h)
private theorem glue82 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,20023,16381,9397,73,5] 65537) : False := by
  exact glue81 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue83 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,75181,20023,16381,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact c52 C (incl hs h (by decide))
  · exact c53 C (excl hs h)
private theorem glue84 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,75181,20023,16381,9397,73,5] 262145) : False := by
  exact glue83 C (extend (F := [5,7]) C hs (by decide +kernel))
private theorem glue85 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524221,262111,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,75181,20023,16381,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue84 C (incl hs h (by decide))
  · exact c54 C (excl hs h)
private theorem glue86 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,75181,20023,16381,9397,73,5] 262145) : False := by
  by_cases h : 524221 ∈ P
  · exact glue85 C (incl hs h (by decide))
  · exact c55 C (excl hs h)
private theorem glue87 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,75181,20023,16381,9397,73,5] 131073) : False := by
  exact glue86 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue88 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,75181,20023,16381,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact glue87 C (incl hs h (by decide))
  · exact c56 C (excl hs h)
private theorem glue89 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,75181,20023,16381,9397,73,5] 65537) : False := by
  exact glue88 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue90 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,20023,16381,9397,73,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact glue82 C (incl hs h (by decide))
  · exact glue89 C (excl hs h)
private theorem glue91 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [20023,16381,9397,73,5] 65537) : False := by
  by_cases h : 75181 ∈ P
  · exact c18 C (incl hs h (by decide))
  · exact glue90 C (excl hs h)
private theorem glue92 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [20023,16381,9397,73,5] 32769) : False := by
  exact glue91 C (extend (F := [3,7]) C hs (by decide +kernel))
private theorem glue93 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [185221,131071,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [37591,20023,16381,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact c57 C (incl hs h (by decide))
  · exact c58 C (excl hs h)
private theorem glue94 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [37591,20023,16381,9397,73,5] 131073) : False := by
  by_cases h : 185221 ∈ P
  · exact glue93 C (incl hs h (by decide))
  · exact c59 C (excl hs h)
private theorem glue95 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [37591,20023,16381,9397,73,5] 65537) : False := by
  exact glue94 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue96 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [37591,20023,16381,9397,73,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact glue95 C (incl hs h (by decide))
  · exact c60 C (excl hs h)
private theorem glue97 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [37591,20023,16381,9397,73,5] 32769) : False := by
  exact glue96 C (extend (F := [3,7]) C hs (by decide +kernel))
private theorem glue98 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [20023,16381,9397,73,5] 32769) : False := by
  by_cases h : 37591 ∈ P
  · exact glue92 C (incl hs h (by decide))
  · exact glue97 C (excl hs h)
private theorem glue99 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [20023,16381,9397,73,5] 16385) : False := by
  exact glue98 C (extend (F := [3,5,7,19]) C hs (by decide +kernel))
private theorem glue100 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,9397,73,5] 16385) : False := by
  by_cases h : 20023 ∈ P
  · exact c17 C (incl hs h (by decide))
  · exact glue99 C (excl hs h)
private theorem glue101 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,9397,73,5] 8193) : False := by
  exact glue100 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue102 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9397,73,5] 8193) : False := by
  by_cases h : 16381 ∈ P
  · exact c16 C (incl hs h (by decide))
  · exact glue101 C (excl hs h)
private theorem glue103 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,15378431,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [66572383,61513723,33548287,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 67108865) : False := by
  exact c70 C (extend (F := [3,7,13,1381]) C hs (by decide +kernel))
private theorem glue104 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,15378431,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [66572383,61513723,33548287,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 33554433) : False := by
  exact glue103 C (extend (F := [3,5,17]) C hs (by decide +kernel))
private theorem glue105 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,15378431,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [61513723,33548287,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 33554433) : False := by
  by_cases h : 66572383 ∈ P
  · exact c69 C (incl hs h (by decide))
  · exact glue104 C (excl hs h)
private theorem glue106 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,15378431,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [33548287,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 33554433) : False := by
  by_cases h : 61513723 ∈ P
  · exact c68 C (incl hs h (by decide))
  · exact glue105 C (excl hs h)
private theorem glue107 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,15378431,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [33548287,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 16777217) : False := by
  exact glue106 C (extend (F := [3,5,31]) C hs (by decide +kernel))
private theorem glue108 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15378431,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [33548287,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 16777217) : False := by
  by_cases h : 33554167 ∈ P
  · exact glue107 C (incl hs h (by decide))
  · exact c71 C (excl hs h)
private theorem glue109 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15378431,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 16777217) : False := by
  by_cases h : 33548287 ∈ P
  · exact c67 C (incl hs h (by decide))
  · exact glue108 C (excl hs h)
private theorem glue110 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15378431,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 8388609) : False := by
  exact glue109 C (extend (F := [3,5,13,113]) C hs (by decide +kernel))
private theorem glue111 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,33548287,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15378431,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 33554433) : False := by
  by_cases h : 49938431 ∈ P
  · exact c72 C (incl hs h (by decide))
  · exact c73 C (excl hs h)
private theorem glue112 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,33548287,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15378431,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 16777217) : False := by
  exact glue111 C (extend (F := [3,5,13,17,19,31,499]) C hs (by decide +kernel))
private theorem glue113 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33548287,4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15378431,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 16777217) : False := by
  by_cases h : 33554167 ∈ P
  · exact glue112 C (incl hs h (by decide))
  · exact c74 C (excl hs h)
private theorem glue114 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15378431,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 16777217) : False := by
  by_cases h : 33548287 ∈ P
  · exact glue113 C (incl hs h (by decide))
  · exact c75 C (excl hs h)
private theorem glue115 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15378431,12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 8388609) : False := by
  exact glue114 C (extend (F := [3,5,11,13,23,113]) C hs (by decide +kernel))
private theorem glue116 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [12482321,10172191,7629143,6291437,72073,20023,15583,9397,73,5] 8388609) : False := by
  by_cases h : 15378431 ∈ P
  · exact glue110 C (incl hs h (by decide))
  · exact glue115 C (excl hs h)
private theorem glue117 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [10172191,7629143,6291437,72073,20023,15583,9397,73,5] 8388609) : False := by
  by_cases h : 12482321 ∈ P
  · exact c66 C (incl hs h (by decide))
  · exact glue116 C (excl hs h)
private theorem glue118 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [7629143,6291437,72073,20023,15583,9397,73,5] 8388609) : False := by
  by_cases h : 10172191 ∈ P
  · exact c65 C (incl hs h (by decide))
  · exact glue117 C (excl hs h)
private theorem glue119 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [7629143,6291437,72073,20023,15583,9397,73,5] 4194305) : False := by
  exact glue118 C (extend (F := [3,5,7,11,19,29,47,73]) C hs (by decide +kernel))
private theorem glue120 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,72073,20023,15583,9397,73,5] 4194305) : False := by
  by_cases h : 7629143 ∈ P
  · exact c64 C (incl hs h (by decide))
  · exact glue119 C (excl hs h)
private theorem glue121 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6291437 ∈ P
  · exact c63 C (incl hs h (by decide))
  · exact glue120 C (excl hs h)
private theorem glue122 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 2097153) : False := by
  exact glue121 C (extend (F := [3,5,11,13,41,113,347]) C hs (by decide +kernel))
private theorem glue123 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [7629143,6291437,4194271,72073,20023,15583,9397,73,5] 8388609) : False := by
  by_cases h : 10172191 ∈ P
  · exact c78 C (incl hs h (by decide))
  · exact c79 C (excl hs h)
private theorem glue124 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [7629143,6291437,4194271,72073,20023,15583,9397,73,5] 4194305) : False := by
  exact glue123 C (extend (F := [3,5,7,11,19,29,47,73,1873]) C hs (by decide +kernel))
private theorem glue125 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,4194271,72073,20023,15583,9397,73,5] 4194305) : False := by
  by_cases h : 7629143 ∈ P
  · exact c77 C (incl hs h (by decide))
  · exact glue124 C (excl hs h)
private theorem glue126 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,72073,20023,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6291437 ∈ P
  · exact c76 C (incl hs h (by decide))
  · exact glue125 C (excl hs h)
private theorem glue127 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,72073,20023,15583,9397,73,5] 2097153) : False := by
  exact glue126 C (extend (F := [3,5,11,13,41,113,347]) C hs (by decide +kernel))
private theorem glue128 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact glue122 C (incl hs h (by decide))
  · exact glue127 C (excl hs h)
private theorem glue129 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 1048577) : False := by
  exact glue128 C (extend (F := [3,5,7,71,233,659]) C hs (by decide +kernel))
private theorem glue130 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1153183,72073,20023,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6291437 ∈ P
  · exact c80 C (incl hs h (by decide))
  · exact c81 C (excl hs h)
private theorem glue131 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1153183,72073,20023,15583,9397,73,5] 2097153) : False := by
  exact glue130 C (extend (F := [3,5,11,13,17,41,113,347]) C hs (by decide +kernel))
private theorem glue132 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1153183,72073,20023,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact glue131 C (incl hs h (by decide))
  · exact c82 C (excl hs h)
private theorem glue133 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1153183,72073,20023,15583,9397,73,5] 1048577) : False := by
  exact glue132 C (extend (F := [3,5,7,71,233,659]) C hs (by decide +kernel))
private theorem glue134 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1153183 ∈ P
  · exact glue129 C (incl hs h (by decide))
  · exact glue133 C (excl hs h)
private theorem glue135 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 524289) : False := by
  exact glue134 C (extend (F := [3,7,13,17]) C hs (by decide +kernel))
private theorem glue136 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,72073,20023,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c83 C (incl hs h (by decide))
  · exact c84 C (excl hs h)
private theorem glue137 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,72073,20023,15583,9397,73,5] 1048577) : False := by
  exact glue136 C (extend (F := [3,5,7,71,233,659]) C hs (by decide +kernel))
private theorem glue138 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,72073,20023,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1153183 ∈ P
  · exact glue137 C (incl hs h (by decide))
  · exact c85 C (excl hs h)
private theorem glue139 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,72073,20023,15583,9397,73,5] 524289) : False := by
  exact glue138 C (extend (F := [3,7,13,17]) C hs (by decide +kernel))
private theorem glue140 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact glue135 C (incl hs h (by decide))
  · exact glue139 C (excl hs h)
private theorem glue141 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 262145) : False := by
  exact glue140 C (extend (F := [3,5,7,19]) C hs (by decide +kernel))
private theorem glue142 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue141 C (incl hs h (by decide))
  · exact c86 C (excl hs h)
private theorem glue143 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 131073) : False := by
  exact glue142 C (extend (F := [3,5,11]) C hs (by decide +kernel))
private theorem glue144 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 65537) : False := by
  exact glue143 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue145 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,20023,15583,9397,73,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact glue144 C (incl hs h (by decide))
  · exact c87 C (excl hs h)
private theorem glue146 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [20023,15583,9397,73,5] 65537) : False := by
  by_cases h : 72073 ∈ P
  · exact c62 C (incl hs h (by decide))
  · exact glue145 C (excl hs h)
private theorem glue147 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [36037,16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [20023,15583,9397,73,5] 32769) : False := by
  exact glue146 C (extend (F := [3,7]) C hs (by decide +kernel))
private theorem glue148 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [36037,20023,15583,9397,73,5] 32769) : False := by
  by_cases h : 37591 ∈ P
  · exact c88 C (incl hs h (by decide))
  · exact c89 C (excl hs h)
private theorem glue149 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [20023,15583,9397,73,5] 32769) : False := by
  by_cases h : 36037 ∈ P
  · exact glue147 C (incl hs h (by decide))
  · exact glue148 C (excl hs h)
private theorem glue150 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [20023,15583,9397,73,5] 16385) : False := by
  exact glue149 C (extend (F := [3,7,19,181]) C hs (by decide +kernel))
private theorem glue151 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15583,9397,73,5] 16385) : False := by
  by_cases h : 20023 ∈ P
  · exact c61 C (incl hs h (by decide))
  · exact glue150 C (excl hs h)
private theorem glue152 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16381,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15583,9397,73,5] 8193) : False := by
  exact glue151 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue153 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [27676031,9225343,6290681,5085841,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 30755327 ∈ P
  · exact c99 C (incl hs h (by decide))
  · exact c100 C (excl hs h)
private theorem glue154 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9225343,6290681,5085841,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 27676031 ∈ P
  · exact c98 C (incl hs h (by decide))
  · exact glue153 C (excl hs h)
private theorem glue155 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9225343,6290681,5085841,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 8388609) : False := by
  exact glue154 C (extend (F := [3,5,7,11,19,23,113]) C hs (by decide +kernel))
private theorem glue156 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,5085841,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9225343 ∈ P
  · exact c97 C (incl hs h (by decide))
  · exact glue155 C (excl hs h)
private theorem glue157 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,5085841,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 4194305) : False := by
  exact glue156 C (extend (F := [3,5,7,23,47,73,359]) C hs (by decide +kernel))
private theorem glue158 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [5085841,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6290681 ∈ P
  · exact c96 C (incl hs h (by decide))
  · exact glue157 C (excl hs h)
private theorem glue159 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 5085841 ∈ P
  · exact c95 C (incl hs h (by decide))
  · exact glue158 C (excl hs h)
private theorem glue160 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 2097153) : False := by
  exact glue159 C (extend (F := [3,5,11,13,229]) C hs (by decide +kernel))
private theorem glue161 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [162746911,67108351,9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [61030091,55352057,40686727,6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 268435457) : False := by
  by_cases h : 402603647 ∈ P
  · exact c105 C (incl hs h (by decide))
  · exact c106 C (excl hs h)
private theorem glue162 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [162746911,67108351,9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [61030091,55352057,40686727,6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 134217729) : False := by
  exact glue161 C (extend (F := [3,11,1223,1319]) C hs (by decide +kernel))
private theorem glue163 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [61030091,55352057,40686727,6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 162746911 ∈ P
  · exact glue162 C (incl hs h (by decide))
  · exact c107 C (excl hs h)
private theorem glue164 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [61030091,55352057,40686727,6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 67108865) : False := by
  exact glue163 C (extend (F := [3,5,7,31,17291]) C hs (by decide +kernel))
private theorem glue165 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [61030091,55352057,40686727,6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 33554433) : False := by
  exact glue164 C (extend (F := [3,5,7669]) C hs (by decide +kernel))
private theorem glue166 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [61030091,55352057,40686727,6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 67108351 ∈ P
  · exact glue165 C (incl hs h (by decide))
  · exact c108 C (excl hs h)
private theorem glue167 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [55352057,40686727,6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 61030091 ∈ P
  · exact c104 C (incl hs h (by decide))
  · exact glue166 C (excl hs h)
private theorem glue168 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [40686727,6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 55352057 ∈ P
  · exact c103 C (incl hs h (by decide))
  · exact glue167 C (excl hs h)
private theorem glue169 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 40686727 ∈ P
  · exact c102 C (incl hs h (by decide))
  · exact glue168 C (excl hs h)
private theorem glue170 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 16777217) : False := by
  exact glue169 C (extend (F := [3,5,19,29,31,113,233]) C hs (by decide +kernel))
private theorem glue171 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9225343,5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 8388609) : False := by
  exact glue170 C (extend (F := [3,5,11,13,19,71]) C hs (by decide +kernel))
private theorem glue172 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9225343 ∈ P
  · exact glue171 C (incl hs h (by decide))
  · exact c109 C (excl hs h)
private theorem glue173 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 4194305) : False := by
  exact glue172 C (extend (F := [3,5,47,359,1873]) C hs (by decide +kernel))
private theorem glue174 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [5085841,1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6290681 ∈ P
  · exact c101 C (incl hs h (by decide))
  · exact glue173 C (excl hs h)
private theorem glue175 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,5085841,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9225343 ∈ P
  · exact c111 C (incl hs h (by decide))
  · exact c112 C (excl hs h)
private theorem glue176 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,5085841,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 4194305) : False := by
  exact glue175 C (extend (F := [3,5,23,47,73,359,1873]) C hs (by decide +kernel))
private theorem glue177 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [5085841,4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6290681 ∈ P
  · exact c110 C (incl hs h (by decide))
  · exact glue176 C (excl hs h)
private theorem glue178 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 5085841 ∈ P
  · exact glue174 C (incl hs h (by decide))
  · exact glue177 C (excl hs h)
private theorem glue179 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 2097153) : False := by
  exact glue178 C (extend (F := [3,5,11,13,229]) C hs (by decide +kernel))
private theorem glue180 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,2096893,524287,262111,160183,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact glue160 C (incl hs h (by decide))
  · exact glue179 C (excl hs h)
private theorem glue181 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,524287,262111,160183,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2562943 ∈ P
  · exact c94 C (incl hs h (by decide))
  · exact glue180 C (excl hs h)
private theorem glue182 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,524287,262111,160183,16381,15583,9397,73,5] 1048577) : False := by
  exact glue181 C (extend (F := [3,5,7,71,263]) C hs (by decide +kernel))
private theorem glue183 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 2096893 ∈ P
  · exact c93 C (incl hs h (by decide))
  · exact glue182 C (excl hs h)
private theorem glue184 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,16381,15583,9397,73,5] 524289) : False := by
  exact glue183 C (extend (F := [3,5,7,13,17]) C hs (by decide +kernel))
private theorem glue185 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,524287,262111,160183,16381,15583,9397,73,5] 1048577) : False := by
  exact c113 C (extend (F := [3,5,7,23,71,263]) C hs (by decide +kernel))
private theorem glue186 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,524287,262111,160183,16381,15583,9397,73,5] 524289) : False := by
  exact glue185 C (extend (F := [3,5,7,13,17]) C hs (by decide +kernel))
private theorem glue187 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048447 ∈ P
  · exact glue184 C (incl hs h (by decide))
  · exact glue186 C (excl hs h)
private theorem glue188 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,16381,15583,9397,73,5] 262145) : False := by
  exact glue187 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue189 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,160183,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact c92 C (incl hs h (by decide))
  · exact glue188 C (excl hs h)
private theorem glue190 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,160183,16381,15583,9397,73,5] 131073) : False := by
  exact glue189 C (extend (F := [3,5,11]) C hs (by decide +kernel))
private theorem glue191 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact c91 C (incl hs h (by decide))
  · exact glue190 C (excl hs h)
private theorem glue192 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 160183 ∈ P
  · exact c90 C (incl hs h (by decide))
  · exact glue191 C (excl hs h)
private theorem glue193 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,15583,9397,73,5] 65537) : False := by
  exact glue192 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue194 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,131071,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact c115 C (incl hs h (by decide))
  · exact c116 C (excl hs h)
private theorem glue195 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,131071,16381,15583,9397,73,5] 131073) : False := by
  exact glue194 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue196 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact c114 C (incl hs h (by decide))
  · exact glue195 C (excl hs h)
private theorem glue197 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9225343,5085841,1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,2562943,160183,131071,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 40686727 ∈ P
  · exact c119 C (incl hs h (by decide))
  · exact c120 C (excl hs h)
private theorem glue198 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9225343,5085841,1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,2562943,160183,131071,16381,15583,9397,73,5] 16777217) : False := by
  exact glue197 C (extend (F := [3,5,13,19,31]) C hs (by decide +kernel))
private theorem glue199 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9225343,5085841,1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,2562943,160183,131071,16381,15583,9397,73,5] 8388609) : False := by
  exact glue198 C (extend (F := [3,5,7,11,13,1447]) C hs (by decide +kernel))
private theorem glue200 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [5085841,1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,2562943,160183,131071,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9225343 ∈ P
  · exact glue199 C (incl hs h (by decide))
  · exact c121 C (excl hs h)
private theorem glue201 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [5085841,1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,2562943,160183,131071,16381,15583,9397,73,5] 4194305) : False := by
  exact glue200 C (extend (F := [3,5,7,29,47,359]) C hs (by decide +kernel))
private theorem glue202 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [5085841,1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,160183,131071,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6291437 ∈ P
  · exact c118 C (incl hs h (by decide))
  · exact glue201 C (excl hs h)
private theorem glue203 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,160183,131071,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 5085841 ∈ P
  · exact glue202 C (incl hs h (by decide))
  · exact c122 C (excl hs h)
private theorem glue204 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,160183,131071,16381,15583,9397,73,5] 2097153) : False := by
  exact glue203 C (extend (F := [3,5,11,13,41,229]) C hs (by decide +kernel))
private theorem glue205 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2562943 ∈ P
  · exact c117 C (incl hs h (by decide))
  · exact glue204 C (excl hs h)
private theorem glue206 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,16381,15583,9397,73,5] 1048577) : False := by
  exact glue205 C (extend (F := [3,5,7,71,263]) C hs (by decide +kernel))
private theorem glue207 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,16381,15583,9397,73,5] 524289) : False := by
  exact glue206 C (extend (F := [3,5,7,17]) C hs (by decide +kernel))
private theorem glue208 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact glue207 C (incl hs h (by decide))
  · exact c123 C (excl hs h)
private theorem glue209 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,16381,15583,9397,73,5] 262145) : False := by
  exact glue208 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue210 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524221,262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue209 C (incl hs h (by decide))
  · exact c124 C (excl hs h)
private theorem glue211 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524221 ∈ P
  · exact glue210 C (incl hs h (by decide))
  · exact c125 C (excl hs h)
private theorem glue212 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,16381,15583,9397,73,5] 131073) : False := by
  exact glue211 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue213 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact glue212 C (incl hs h (by decide))
  · exact c126 C (excl hs h)
private theorem glue214 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 160183 ∈ P
  · exact glue196 C (incl hs h (by decide))
  · exact glue213 C (excl hs h)
private theorem glue215 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,16381,15583,9397,73,5] 65537) : False := by
  exact glue214 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue216 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [72073,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,15583,9397,73,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact glue193 C (incl hs h (by decide))
  · exact glue215 C (excl hs h)
private theorem glue217 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [13838207,6291437,3844391,1281463,1153183,72073,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 15377567 ∈ P
  · exact c132 C (incl hs h (by decide))
  · exact c133 C (excl hs h)
private theorem glue218 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,3844391,1281463,1153183,72073,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 13838207 ∈ P
  · exact c131 C (incl hs h (by decide))
  · exact glue217 C (excl hs h)
private theorem glue219 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,3844391,1281463,1153183,72073,16381,15583,9397,73,5] 4194305) : False := by
  exact glue218 C (extend (F := [3,5,7,29,47,73,113,131]) C hs (by decide +kernel))
private theorem glue220 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3844391,1281463,1153183,72073,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6291437 ∈ P
  · exact c130 C (incl hs h (by decide))
  · exact glue219 C (excl hs h)
private theorem glue221 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3844391,1281463,1153183,72073,16381,15583,9397,73,5] 2097153) : False := by
  exact glue220 C (extend (F := [3,5,11,13,17,41]) C hs (by decide +kernel))
private theorem glue222 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3844391,1281463,1153183,72073,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact glue221 C (incl hs h (by decide))
  · exact c134 C (excl hs h)
private theorem glue223 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,1153183,72073,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3844391 ∈ P
  · exact c129 C (incl hs h (by decide))
  · exact glue222 C (excl hs h)
private theorem glue224 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,1153183,72073,16381,15583,9397,73,5] 1048577) : False := by
  exact glue223 C (extend (F := [3,5,7,71]) C hs (by decide +kernel))
private theorem glue225 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1153183,72073,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1281463 ∈ P
  · exact c128 C (incl hs h (by decide))
  · exact glue224 C (excl hs h)
private theorem glue226 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1153183 ∈ P
  · exact c127 C (incl hs h (by decide))
  · exact glue225 C (excl hs h)
private theorem glue227 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 524289) : False := by
  exact glue226 C (extend (F := [3,13,17]) C hs (by decide +kernel))
private theorem glue228 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3844391,3145721,1281463,1048573,72073,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact c138 C (incl hs h (by decide))
  · exact c139 C (excl hs h)
private theorem glue229 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,1281463,1048573,72073,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3844391 ∈ P
  · exact c137 C (incl hs h (by decide))
  · exact glue228 C (excl hs h)
private theorem glue230 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,1048573,72073,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c136 C (incl hs h (by decide))
  · exact glue229 C (excl hs h)
private theorem glue231 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,1048573,72073,16381,15583,9397,73,5] 1048577) : False := by
  exact glue230 C (extend (F := [3,5,7,71]) C hs (by decide +kernel))
private theorem glue232 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1153183,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,72073,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1281463 ∈ P
  · exact c135 C (incl hs h (by decide))
  · exact glue231 C (excl hs h)
private theorem glue233 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1281463,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,1153183,1048573,72073,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact c141 C (incl hs h (by decide))
  · exact c142 C (excl hs h)
private theorem glue234 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1281463,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1153183,1048573,72073,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c140 C (incl hs h (by decide))
  · exact glue233 C (excl hs h)
private theorem glue235 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1281463,524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1153183,1048573,72073,16381,15583,9397,73,5] 1048577) : False := by
  exact glue234 C (extend (F := [3,5,7,71]) C hs (by decide +kernel))
private theorem glue236 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1153183,1048573,72073,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1281463 ∈ P
  · exact glue235 C (incl hs h (by decide))
  · exact c143 C (excl hs h)
private theorem glue237 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,72073,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1153183 ∈ P
  · exact glue232 C (incl hs h (by decide))
  · exact glue236 C (excl hs h)
private theorem glue238 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,72073,16381,15583,9397,73,5] 524289) : False := by
  exact glue237 C (extend (F := [3,13,17]) C hs (by decide +kernel))
private theorem glue239 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact glue227 C (incl hs h (by decide))
  · exact glue238 C (excl hs h)
private theorem glue240 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 262145) : False := by
  exact glue239 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue241 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524221,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue240 C (incl hs h (by decide))
  · exact c144 C (excl hs h)
private theorem glue242 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524221,72073,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1153183 ∈ P
  · exact c145 C (incl hs h (by decide))
  · exact c146 C (excl hs h)
private theorem glue243 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524221,72073,16381,15583,9397,73,5] 524289) : False := by
  exact glue242 C (extend (F := [3,13,17]) C hs (by decide +kernel))
private theorem glue244 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524221,72073,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact glue243 C (incl hs h (by decide))
  · exact c147 C (excl hs h)
private theorem glue245 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524221,72073,16381,15583,9397,73,5] 262145) : False := by
  exact glue244 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue246 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524221,72073,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue245 C (incl hs h (by decide))
  · exact c148 C (excl hs h)
private theorem glue247 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524221 ∈ P
  · exact glue241 C (incl hs h (by decide))
  · exact glue246 C (excl hs h)
private theorem glue248 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 131073) : False := by
  exact glue247 C (extend (F := [3,5,11]) C hs (by decide +kernel))
private theorem glue249 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,1048447,524287,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,72073,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1153183 ∈ P
  · exact c149 C (incl hs h (by decide))
  · exact c150 C (excl hs h)
private theorem glue250 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,1048447,524287,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,72073,16381,15583,9397,73,5] 524289) : False := by
  exact glue249 C (extend (F := [3,13,17]) C hs (by decide +kernel))
private theorem glue251 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,262111,72073,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1153183 ∈ P
  · exact c151 C (incl hs h (by decide))
  · exact c152 C (excl hs h)
private theorem glue252 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,262111,72073,16381,15583,9397,73,5] 524289) : False := by
  exact glue251 C (extend (F := [3,13,17]) C hs (by decide +kernel))
private theorem glue253 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,72073,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact glue250 C (incl hs h (by decide))
  · exact glue252 C (excl hs h)
private theorem glue254 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,72073,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048447 ∈ P
  · exact glue253 C (incl hs h (by decide))
  · exact c153 C (excl hs h)
private theorem glue255 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,72073,16381,15583,9397,73,5] 262145) : False := by
  exact glue254 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue256 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,72073,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue255 C (incl hs h (by decide))
  · exact c154 C (excl hs h)
private theorem glue257 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,72073,16381,15583,9397,73,5] 131073) : False := by
  exact glue256 C (extend (F := [3,5,11]) C hs (by decide +kernel))
private theorem glue258 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact glue248 C (incl hs h (by decide))
  · exact glue257 C (excl hs h)
private theorem glue259 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,72073,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524221 ∈ P
  · exact c155 C (incl hs h (by decide))
  · exact c156 C (excl hs h)
private theorem glue260 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,72073,16381,15583,9397,73,5] 131073) : False := by
  exact glue259 C (extend (F := [3,5,11]) C hs (by decide +kernel))
private theorem glue261 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,72073,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact glue260 C (incl hs h (by decide))
  · exact c157 C (excl hs h)
private theorem glue262 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 160183 ∈ P
  · exact glue258 C (incl hs h (by decide))
  · exact glue261 C (excl hs h)
private theorem glue263 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 65537) : False := by
  exact glue262 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue264 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,72073,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact c158 C (incl hs h (by decide))
  · exact c159 C (excl hs h)
private theorem glue265 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,72073,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 160183 ∈ P
  · exact glue264 C (incl hs h (by decide))
  · exact c160 C (excl hs h)
private theorem glue266 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,72073,16381,15583,9397,73,5] 65537) : False := by
  exact glue265 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue267 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [72073,16381,15583,9397,73,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact glue263 C (incl hs h (by decide))
  · exact glue266 C (excl hs h)
private theorem glue268 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,15583,9397,73,5] 65537) : False := by
  by_cases h : 72073 ∈ P
  · exact glue216 C (incl hs h (by decide))
  · exact glue267 C (excl hs h)
private theorem glue269 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [36037,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,15583,9397,73,5] 32769) : False := by
  exact glue268 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue270 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [246042617,230956007,30755327,19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 268435457) : False := by
  by_cases h : 402603647 ∈ P
  · exact c175 C (incl hs h (by decide))
  · exact c176 C (excl hs h)
private theorem glue271 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [246042617,230956007,30755327,19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 134217729) : False := by
  exact glue270 C (extend (F := [3,5,7,29,1223,1319,4219]) C hs (by decide +kernel))
private theorem glue272 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [230956007,30755327,19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 246042617 ∈ P
  · exact c174 C (incl hs h (by decide))
  · exact glue271 C (excl hs h)
private theorem glue273 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 230956007 ∈ P
  · exact c173 C (incl hs h (by decide))
  · exact glue272 C (excl hs h)
private theorem glue274 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  exact glue273 C (extend (F := [3,5,7,17,31,139,17291]) C hs (by decide +kernel))
private theorem glue275 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  exact glue274 C (extend (F := [3,5,13,19,47,61,7669]) C hs (by decide +kernel))
private theorem glue276 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [41007103,9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 67108351 ∈ P
  · exact glue275 C (incl hs h (by decide))
  · exact c177 C (excl hs h)
private theorem glue277 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 41007103 ∈ P
  · exact glue276 C (incl hs h (by decide))
  · exact c178 C (excl hs h)
private theorem glue278 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue277 C (extend (F := [3,5,11,19,29,31,113,233,1259]) C hs (by decide +kernel))
private theorem glue279 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [19502401,16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 30755327 ∈ P
  · exact c172 C (incl hs h (by decide))
  · exact glue278 C (excl hs h)
private theorem glue280 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 19502401 ∈ P
  · exact c171 C (incl hs h (by decide))
  · exact glue279 C (excl hs h)
private theorem glue281 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16777183,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue280 C (extend (F := [3,5,7,11,19,31,47,71]) C hs (by decide +kernel))
private theorem glue282 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 16777183 ∈ P
  · exact c170 C (incl hs h (by decide))
  · exact glue281 C (excl hs h)
private theorem glue283 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9623167,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 19502401 ∈ P
  · exact c179 C (incl hs h (by decide))
  · exact c180 C (excl hs h)
private theorem glue284 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9623167,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue283 C (extend (F := [3,5,7,11,17,19,31,71]) C hs (by decide +kernel))
private theorem glue285 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9623167,6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 16777183 ∈ P
  · exact glue284 C (incl hs h (by decide))
  · exact c181 C (excl hs h)
private theorem glue286 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9623167 ∈ P
  · exact glue282 C (incl hs h (by decide))
  · exact glue285 C (excl hs h)
private theorem glue287 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue286 C (extend (F := [3,5,23,47,1873]) C hs (by decide +kernel))
private theorem glue288 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6290681 ∈ P
  · exact c169 C (incl hs h (by decide))
  · exact glue287 C (excl hs h)
private theorem glue289 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue288 C (extend (F := [3,5,7,11,13,67,113]) C hs (by decide +kernel))
private theorem glue290 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact c168 C (incl hs h (by decide))
  · exact glue289 C (excl hs h)
private theorem glue291 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c167 C (incl hs h (by decide))
  · exact glue290 C (excl hs h)
private theorem glue292 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2405791,2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2562943 ∈ P
  · exact c166 C (incl hs h (by decide))
  · exact glue291 C (excl hs h)
private theorem glue293 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact c165 C (incl hs h (by decide))
  · exact glue292 C (excl hs h)
private theorem glue294 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1048573,262111,160183,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue293 C (extend (F := [3,7,59,71,1109]) C hs (by decide +kernel))
private theorem glue295 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,262111,160183,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 2096893 ∈ P
  · exact c164 C (incl hs h (by decide))
  · exact glue294 C (excl hs h)
private theorem glue296 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,262111,160183,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue295 C (extend (F := [3,5,7,13]) C hs (by decide +kernel))
private theorem glue297 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,160183,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact c163 C (incl hs h (by decide))
  · exact glue296 C (excl hs h)
private theorem glue298 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [246042617,230956007,47868203,30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 268435457) : False := by
  by_cases h : 536866807 ∈ P
  · exact c191 C (incl hs h (by decide))
  · exact c192 C (excl hs h)
private theorem glue299 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [246042617,230956007,47868203,30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 134217729) : False := by
  exact glue298 C (extend (F := [3,5,7,1223,4219]) C hs (by decide +kernel))
private theorem glue300 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [230956007,47868203,30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 246042617 ∈ P
  · exact c190 C (incl hs h (by decide))
  · exact glue299 C (excl hs h)
private theorem glue301 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 230956007 ∈ P
  · exact c189 C (incl hs h (by decide))
  · exact glue300 C (excl hs h)
private theorem glue302 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  exact glue301 C (extend (F := [3,5,7,11,13,19,31,139,6761]) C hs (by decide +kernel))
private theorem glue303 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,41007103,9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  exact glue302 C (extend (F := [3,11,13,47,53,61,1201,7669]) C hs (by decide +kernel))
private theorem glue304 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [41007103,9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 67108351 ∈ P
  · exact glue303 C (incl hs h (by decide))
  · exact c193 C (excl hs h)
private theorem glue305 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [41007103,9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 47868203 ∈ P
  · exact c188 C (incl hs h (by decide))
  · exact glue304 C (excl hs h)
private theorem glue306 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [41007103,30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 47868203 ∈ P
  · exact c194 C (incl hs h (by decide))
  · exact c195 C (excl hs h)
private theorem glue307 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 41007103 ∈ P
  · exact glue305 C (incl hs h (by decide))
  · exact glue306 C (excl hs h)
private theorem glue308 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue307 C (extend (F := [3,5,11,13,19,31,43,233,787,1259]) C hs (by decide +kernel))
private theorem glue309 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [19502401,6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 30755327 ∈ P
  · exact c187 C (incl hs h (by decide))
  · exact glue308 C (excl hs h)
private theorem glue310 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 19502401 ∈ P
  · exact c186 C (incl hs h (by decide))
  · exact glue309 C (excl hs h)
private theorem glue311 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue310 C (extend (F := [3,5,7,11,31,71,1531]) C hs (by decide +kernel))
private theorem glue312 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9623167 ∈ P
  · exact glue311 C (incl hs h (by decide))
  · exact c196 C (excl hs h)
private theorem glue313 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue312 C (extend (F := [3,5,7,13,23,47,1873]) C hs (by decide +kernel))
private theorem glue314 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6291437 ∈ P
  · exact c185 C (incl hs h (by decide))
  · exact glue313 C (excl hs h)
private theorem glue315 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue314 C (extend (F := [3,5,7,11,13,61,67,113]) C hs (by decide +kernel))
private theorem glue316 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact c184 C (incl hs h (by decide))
  · exact glue315 C (excl hs h)
private theorem glue317 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2405791,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2562943 ∈ P
  · exact c183 C (incl hs h (by decide))
  · exact glue316 C (excl hs h)
private theorem glue318 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact c182 C (incl hs h (by decide))
  · exact glue317 C (excl hs h)
private theorem glue319 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,160183,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue318 C (extend (F := [3,5,7,23,59,71,1109]) C hs (by decide +kernel))
private theorem glue320 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,160183,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue319 C (extend (F := [3,5,7,13]) C hs (by decide +kernel))
private theorem glue321 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [37491846943,29955677783,19708239871,15746721791,14977838891,12254260223,7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 34359738369) : False := by
  by_cases h : 39411668161 ∈ P
  · exact c216 C (incl hs h (by decide))
  · exact c217 C (excl hs h)
private theorem glue322 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [29955677783,19708239871,15746721791,14977838891,12254260223,7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 34359738369) : False := by
  by_cases h : 37491846943 ∈ P
  · exact c215 C (incl hs h (by decide))
  · exact glue321 C (excl hs h)
private theorem glue323 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [29955677783,19708239871,15746721791,14977838891,12254260223,7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 17179869185) : False := by
  exact glue322 C (extend (F := [3,5,7,11,13,31,3083,4241,17839,33773]) C hs (by decide +kernel))
private theorem glue324 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [19708239871,15746721791,14977838891,12254260223,7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 17179869185) : False := by
  by_cases h : 29955677783 ∈ P
  · exact c214 C (incl hs h (by decide))
  · exact glue323 C (excl hs h)
private theorem glue325 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15746721791,14977838891,12254260223,7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 17179869185) : False := by
  by_cases h : 19708239871 ∈ P
  · exact c213 C (incl hs h (by decide))
  · exact glue324 C (excl hs h)
private theorem glue326 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15746721791,14977838891,12254260223,7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8589934593) : False := by
  exact glue325 C (extend (F := [3,5,7,11,17,23,59,109,467,1237,12893]) C hs (by decide +kernel))
private theorem glue327 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [14977838891,12254260223,7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8589934593) : False := by
  by_cases h : 15746721791 ∈ P
  · exact c212 C (incl hs h (by decide))
  · exact glue326 C (excl hs h)
private theorem glue328 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [12254260223,7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8589934593) : False := by
  by_cases h : 14977838891 ∈ P
  · exact c211 C (incl hs h (by decide))
  · exact glue327 C (excl hs h)
private theorem glue329 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8589934593) : False := by
  by_cases h : 12254260223 ∈ P
  · exact c210 C (incl hs h (by decide))
  · exact glue328 C (excl hs h)
private theorem glue330 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [7390589951,4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4294967297) : False := by
  exact glue329 C (extend (F := [3,5,7,19,43,59,79,101,127,419,30431]) C hs (by decide +kernel))
private theorem glue331 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4294967297) : False := by
  by_cases h : 7390589951 ∈ P
  · exact c209 C (incl hs h (by decide))
  · exact glue330 C (excl hs h)
private theorem glue332 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4085219953,3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2147483649) : False := by
  exact glue331 C (extend (F := [3,5,7,43,113,151,431,9241,33601]) C hs (by decide +kernel))
private theorem glue333 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3221200127,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2147483649) : False := by
  by_cases h : 4085219953 ∈ P
  · exact c208 C (incl hs h (by decide))
  · exact glue332 C (excl hs h)
private theorem glue334 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2147483649) : False := by
  by_cases h : 3221200127 ∈ P
  · exact c207 C (incl hs h (by decide))
  · exact glue333 C (excl hs h)
private theorem glue335 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2147483647,16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 1073741825) : False := by
  exact glue334 C (extend (F := [3,5,7,11,17,31,14923]) C hs (by decide +kernel))
private theorem glue336 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2147483647,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2147483649) : False := by
  by_cases h : 3221200127 ∈ P
  · exact c218 C (incl hs h (by decide))
  · exact c219 C (excl hs h)
private theorem glue337 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2147483647,1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 1073741825) : False := by
  exact glue336 C (extend (F := [3,5,7,11,17,31,14923]) C hs (by decide +kernel))
private theorem glue338 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1610600063,1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 1073741825) : False := by
  by_cases h : 2147483647 ∈ P
  · exact glue335 C (incl hs h (by decide))
  · exact glue337 C (excl hs h)
private theorem glue339 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1610416127,1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 1073741825) : False := by
  by_cases h : 1610600063 ∈ P
  · exact c206 C (incl hs h (by decide))
  · exact glue338 C (excl hs h)
private theorem glue340 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1231764991,765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 1073741825) : False := by
  by_cases h : 1610416127 ∈ P
  · exact c205 C (incl hs h (by decide))
  · exact glue339 C (excl hs h)
private theorem glue341 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 1073741825) : False := by
  by_cases h : 1231764991 ∈ P
  · exact c204 C (incl hs h (by decide))
  · exact glue340 C (excl hs h)
private theorem glue342 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [765891263,100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 536870913) : False := by
  exact glue341 C (extend (F := [3,11,19,37,43,113,137,3037,51349]) C hs (by decide +kernel))
private theorem glue343 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 536870913) : False := by
  by_cases h : 765891263 ∈ P
  · exact c203 C (incl hs h (by decide))
  · exact glue342 C (excl hs h)
private theorem glue344 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 268435457) : False := by
  exact glue343 C (extend (F := [3,5,7,13,17,31,47,71,103,233,2551,5011]) C hs (by decide +kernel))
private theorem glue345 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 134217729) : False := by
  exact glue344 C (extend (F := [3,5,7,13,1223,3221,4219]) C hs (by decide +kernel))
private theorem glue346 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [100663097,47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  exact glue345 C (extend (F := [3,5,7,11,13,19,37,41,229,6761]) C hs (by decide +kernel))
private theorem glue347 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  by_cases h : 100663097 ∈ P
  · exact c202 C (incl hs h (by decide))
  · exact glue346 C (excl hs h)
private theorem glue348 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  exact glue347 C (extend (F := [3,7,11,13,47,1201,2707,7669]) C hs (by decide +kernel))
private theorem glue349 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 47868203 ∈ P
  · exact c201 C (incl hs h (by decide))
  · exact glue348 C (excl hs h)
private theorem glue350 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [33554167,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue349 C (extend (F := [3,5,7,11,19,31,37,43,787,2357]) C hs (by decide +kernel))
private theorem glue351 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 33554167 ∈ P
  · exact c200 C (incl hs h (by decide))
  · exact glue350 C (excl hs h)
private theorem glue352 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue351 C (extend (F := [3,5,11,31,1531]) C hs (by decide +kernel))
private theorem glue353 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16777183,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 47868203 ∈ P
  · exact c220 C (incl hs h (by decide))
  · exact c221 C (excl hs h)
private theorem glue354 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16777183,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue353 C (extend (F := [3,5,7,11,19,31,37,43,787,2357]) C hs (by decide +kernel))
private theorem glue355 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16777183,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 33554167 ∈ P
  · exact glue354 C (incl hs h (by decide))
  · exact c222 C (excl hs h)
private theorem glue356 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16777183,15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue355 C (extend (F := [3,5,11,31,47,1531]) C hs (by decide +kernel))
private theorem glue357 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377657,4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 16777183 ∈ P
  · exact glue352 C (incl hs h (by decide))
  · exact glue356 C (excl hs h)
private theorem glue358 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 15377657 ∈ P
  · exact c199 C (incl hs h (by decide))
  · exact glue357 C (excl hs h)
private theorem glue359 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811581,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue358 C (extend (F := [3,5,7,13,23,47]) C hs (by decide +kernel))
private theorem glue360 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 4811581 ∈ P
  · exact c198 C (incl hs h (by decide))
  · exact glue359 C (excl hs h)
private theorem glue361 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue360 C (extend (F := [3,5,7,13,61,113]) C hs (by decide +kernel))
private theorem glue362 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [100663097,47868203,15377657,9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 153970591 ∈ P
  · exact c227 C (incl hs h (by decide))
  · exact c228 C (excl hs h)
private theorem glue363 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [100663097,47868203,15377657,9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  exact glue362 C (extend (F := [3,5,7,11,13,19,31,37,6761]) C hs (by decide +kernel))
private theorem glue364 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,15377657,9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  by_cases h : 100663097 ∈ P
  · exact c226 C (incl hs h (by decide))
  · exact glue363 C (excl hs h)
private theorem glue365 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [67108351,16777183,4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,15377657,9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  exact glue364 C (extend (F := [3,7,11,13,29,47,61,1201,7669]) C hs (by decide +kernel))
private theorem glue366 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,15377657,9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 67108351 ∈ P
  · exact glue365 C (incl hs h (by decide))
  · exact c229 C (excl hs h)
private theorem glue367 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377657,9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 47868203 ∈ P
  · exact c225 C (incl hs h (by decide))
  · exact glue366 C (excl hs h)
private theorem glue368 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377657,9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue367 C (extend (F := [3,5,11,19,31,43,233,787,2357]) C hs (by decide +kernel))
private theorem glue369 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377657,9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue368 C (extend (F := [3,5,11,31,71,1531]) C hs (by decide +kernel))
private theorem glue370 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377657,9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 16777183 ∈ P
  · exact glue369 C (incl hs h (by decide))
  · exact c230 C (excl hs h)
private theorem glue371 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9623161,4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 15377657 ∈ P
  · exact c224 C (incl hs h (by decide))
  · exact glue370 C (excl hs h)
private theorem glue372 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9623161 ∈ P
  · exact c223 C (incl hs h (by decide))
  · exact glue371 C (excl hs h)
private theorem glue373 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue372 C (extend (F := [3,5,7,13,23,47,1873]) C hs (by decide +kernel))
private theorem glue374 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 4811581 ∈ P
  · exact glue373 C (incl hs h (by decide))
  · exact c231 C (excl hs h)
private theorem glue375 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue374 C (extend (F := [3,5,7,11,13,61,113]) C hs (by decide +kernel))
private theorem glue376 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact glue361 C (incl hs h (by decide))
  · exact glue375 C (excl hs h)
private theorem glue377 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2562943,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c197 C (incl hs h (by decide))
  · exact glue376 C (excl hs h)
private theorem glue378 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19502401,9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [76985287,67108351,4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 156019207 ∈ P
  · exact c235 C (incl hs h (by decide))
  · exact c236 C (excl hs h)
private theorem glue379 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19502401,9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [76985287,67108351,4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  exact glue378 C (extend (F := [3,7]) C hs (by decide +kernel))
private theorem glue380 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19502401,9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [67108351,4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  by_cases h : 76985287 ∈ P
  · exact c234 C (incl hs h (by decide))
  · exact glue379 C (excl hs h)
private theorem glue381 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19502401,9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [67108351,4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  exact glue380 C (extend (F := [3,5,11]) C hs (by decide +kernel))
private theorem glue382 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19502401,9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 67108351 ∈ P
  · exact c233 C (incl hs h (by decide))
  · exact glue381 C (excl hs h)
private theorem glue383 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19502401,9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue382 C (extend (F := [3,31,1571]) C hs (by decide +kernel))
private theorem glue384 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [19502401,4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 41007103 ∈ P
  · exact c237 C (incl hs h (by decide))
  · exact c238 C (excl hs h)
private theorem glue385 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [19502401,4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue384 C (extend (F := [3,5,31,1571]) C hs (by decide +kernel))
private theorem glue386 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 19502401 ∈ P
  · exact glue383 C (incl hs h (by decide))
  · exact glue385 C (excl hs h)
private theorem glue387 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue386 C (extend (F := [3,5,19,71,1531]) C hs (by decide +kernel))
private theorem glue388 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9623161 ∈ P
  · exact glue387 C (incl hs h (by decide))
  · exact c239 C (excl hs h)
private theorem glue389 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue388 C (extend (F := [3,7,47]) C hs (by decide +kernel))
private theorem glue390 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 4811581 ∈ P
  · exact glue389 C (incl hs h (by decide))
  · exact c240 C (excl hs h)
private theorem glue391 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue390 C (extend (F := [3,7]) C hs (by decide +kernel))
private theorem glue392 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3145721,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact c232 C (incl hs h (by decide))
  · exact glue391 C (excl hs h)
private theorem glue393 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [76985287,41007103,33554167,16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,30755327,19502401,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  by_cases h : 100663097 ∈ P
  · exact c244 C (incl hs h (by decide))
  · exact c245 C (excl hs h)
private theorem glue394 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [41007103,33554167,16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,30755327,19502401,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 67108865) : False := by
  by_cases h : 76985287 ∈ P
  · exact glue393 C (incl hs h (by decide))
  · exact c246 C (excl hs h)
private theorem glue395 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [41007103,33554167,16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [47868203,30755327,19502401,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  exact glue394 C (extend (F := [3,5,11,13,17,47,1201,7669]) C hs (by decide +kernel))
private theorem glue396 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [41007103,33554167,16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 47868203 ∈ P
  · exact c243 C (incl hs h (by decide))
  · exact glue395 C (excl hs h)
private theorem glue397 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 41007103 ∈ P
  · exact glue396 C (incl hs h (by decide))
  · exact c247 C (excl hs h)
private theorem glue398 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [33554167,16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue397 C (extend (F := [3,5,11,19,31,43,787,1571]) C hs (by decide +kernel))
private theorem glue399 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 33554167 ∈ P
  · exact glue398 C (incl hs h (by decide))
  · exact c248 C (excl hs h)
private theorem glue400 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [19502401,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 30755327 ∈ P
  · exact c242 C (incl hs h (by decide))
  · exact glue399 C (excl hs h)
private theorem glue401 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 19502401 ∈ P
  · exact c241 C (incl hs h (by decide))
  · exact glue400 C (excl hs h)
private theorem glue402 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue401 C (extend (F := [3,5,7,11,31,1531]) C hs (by decide +kernel))
private theorem glue403 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [30755327,19502401,16777183,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 33554167 ∈ P
  · exact c251 C (incl hs h (by decide))
  · exact c252 C (excl hs h)
private theorem glue404 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [19502401,16777183,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 30755327 ∈ P
  · exact c250 C (incl hs h (by decide))
  · exact glue403 C (excl hs h)
private theorem glue405 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16777183,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 19502401 ∈ P
  · exact c249 C (incl hs h (by decide))
  · exact glue404 C (excl hs h)
private theorem glue406 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16777183,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue405 C (extend (F := [3,5,7,11,31,47,1531]) C hs (by decide +kernel))
private theorem glue407 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 16777183 ∈ P
  · exact glue402 C (incl hs h (by decide))
  · exact glue406 C (excl hs h)
private theorem glue408 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9623161,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 16777217) : False := by
  by_cases h : 19502401 ∈ P
  · exact c253 C (incl hs h (by decide))
  · exact c254 C (excl hs h)
private theorem glue409 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [16777183,4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9623161,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue408 C (extend (F := [3,5,7,11,31,1531]) C hs (by decide +kernel))
private theorem glue410 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9623161,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 16777183 ∈ P
  · exact glue409 C (incl hs h (by decide))
  · exact c255 C (excl hs h)
private theorem glue411 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9623161 ∈ P
  · exact glue407 C (incl hs h (by decide))
  · exact glue410 C (excl hs h)
private theorem glue412 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue411 C (extend (F := [3,5,7,13,23,47]) C hs (by decide +kernel))
private theorem glue413 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 4811581 ∈ P
  · exact glue412 C (incl hs h (by decide))
  · exact c256 C (excl hs h)
private theorem glue414 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4194271,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue413 C (extend (F := [3,5,7,13,61,113]) C hs (by decide +kernel))
private theorem glue415 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9623161 ∈ P
  · exact c257 C (incl hs h (by decide))
  · exact c258 C (excl hs h)
private theorem glue416 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue415 C (extend (F := [3,5,7,13,23,47,1873]) C hs (by decide +kernel))
private theorem glue417 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 4811581 ∈ P
  · exact glue416 C (incl hs h (by decide))
  · exact c259 C (excl hs h)
private theorem glue418 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4194271,3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue417 C (extend (F := [3,5,7,11,13,61,113]) C hs (by decide +kernel))
private theorem glue419 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact glue414 C (incl hs h (by decide))
  · exact glue418 C (excl hs h)
private theorem glue420 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact glue392 C (incl hs h (by decide))
  · exact glue419 C (excl hs h)
private theorem glue421 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2562943 ∈ P
  · exact glue377 C (incl hs h (by decide))
  · exact glue420 C (excl hs h)
private theorem glue422 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2562943,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2405791,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact c261 C (incl hs h (by decide))
  · exact c262 C (excl hs h)
private theorem glue423 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2562943,524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2405791,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c260 C (incl hs h (by decide))
  · exact glue422 C (excl hs h)
private theorem glue424 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,2405791,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c263 C (incl hs h (by decide))
  · exact c264 C (excl hs h)
private theorem glue425 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2405791,1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2562943 ∈ P
  · exact glue423 C (incl hs h (by decide))
  · exact glue424 C (excl hs h)
private theorem glue426 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact glue421 C (incl hs h (by decide))
  · exact glue425 C (excl hs h)
private theorem glue427 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue426 C (extend (F := [3,7,23,59,71,1109]) C hs (by decide +kernel))
private theorem glue428 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,1048447,262111,160183,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue427 C (extend (F := [3,5,7,13]) C hs (by decide +kernel))
private theorem glue429 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,160183,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact glue320 C (incl hs h (by decide))
  · exact glue428 C (excl hs h)
private theorem glue430 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,160183,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048447 ∈ P
  · exact glue297 C (incl hs h (by decide))
  · exact glue429 C (excl hs h)
private theorem glue431 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,160183,36037,16381,15583,9397,73,5] 262145) : False := by
  exact glue430 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue432 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2562943,2405791,2096893,1048447,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 4194271 ∈ P
  · exact c265 C (incl hs h (by decide))
  · exact c266 C (excl hs h)
private theorem glue433 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,2096893,1048447,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2562943 ∈ P
  · exact glue432 C (incl hs h (by decide))
  · exact c267 C (excl hs h)
private theorem glue434 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048447,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact glue433 C (incl hs h (by decide))
  · exact c268 C (excl hs h)
private theorem glue435 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048447,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue434 C (extend (F := [3,7,59,71,1109]) C hs (by decide +kernel))
private theorem glue436 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1048447,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,524287,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2562943 ∈ P
  · exact c269 C (incl hs h (by decide))
  · exact c270 C (excl hs h)
private theorem glue437 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,524287,262111,160183,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact glue436 C (incl hs h (by decide))
  · exact c271 C (excl hs h)
private theorem glue438 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,524287,262111,160183,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue437 C (extend (F := [3,7,59,71,1109]) C hs (by decide +kernel))
private theorem glue439 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 2096893 ∈ P
  · exact glue435 C (incl hs h (by decide))
  · exact glue438 C (excl hs h)
private theorem glue440 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue439 C (extend (F := [3,5,7,13]) C hs (by decide +kernel))
private theorem glue441 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048447 ∈ P
  · exact glue440 C (incl hs h (by decide))
  · exact c272 C (excl hs h)
private theorem glue442 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524287,262111,160183,36037,16381,15583,9397,73,5] 262145) : False := by
  exact glue441 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue443 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,160183,36037,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue431 C (incl hs h (by decide))
  · exact glue442 C (excl hs h)
private theorem glue444 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,160183,36037,16381,15583,9397,73,5] 131073) : False := by
  exact glue443 C (extend (F := [3,11,23,53]) C hs (by decide +kernel))
private theorem glue445 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,36037,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact c162 C (incl hs h (by decide))
  · exact glue444 C (excl hs h)
private theorem glue446 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [36037,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 160183 ∈ P
  · exact c161 C (incl hs h (by decide))
  · exact glue445 C (excl hs h)
private theorem glue447 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [36037,16381,15583,9397,73,5] 65537) : False := by
  exact glue446 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue448 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [246041087,230956007,156018241,123020543,61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 1073741825) : False := by
  by_cases h : 2147477503 ∈ P
  · exact c285 C (incl hs h (by decide))
  · exact c286 C (excl hs h)
private theorem glue449 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [246041087,230956007,156018241,123020543,61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 536870913) : False := by
  exact glue448 C (extend (F := [3,5,7,13,19,37,47,691,1151,7681,51349]) C hs (by decide +kernel))
private theorem glue450 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [246041087,230956007,156018241,123020543,61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 268435457) : False := by
  exact glue449 C (extend (F := [3,5,7,29,31,47,233,967]) C hs (by decide +kernel))
private theorem glue451 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [246041087,230956007,156018241,123020543,61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 134217729) : False := by
  exact glue450 C (extend (F := [3,5,11,13,1223,4219]) C hs (by decide +kernel))
private theorem glue452 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [230956007,156018241,123020543,61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 246041087 ∈ P
  · exact c284 C (incl hs h (by decide))
  · exact glue451 C (excl hs h)
private theorem glue453 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [156018241,123020543,61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 230956007 ∈ P
  · exact c283 C (incl hs h (by decide))
  · exact glue452 C (excl hs h)
private theorem glue454 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [123020543,61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 156018241 ∈ P
  · exact c282 C (incl hs h (by decide))
  · exact glue453 C (excl hs h)
private theorem glue455 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [123020543,61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 67108865) : False := by
  exact glue454 C (extend (F := [3,5,7,13,17,19,139]) C hs (by decide +kernel))
private theorem glue456 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 67108865) : False := by
  by_cases h : 123020543 ∈ P
  · exact c281 C (incl hs h (by decide))
  · exact glue455 C (excl hs h)
private theorem glue457 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [61510271,15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 33554433) : False := by
  exact glue456 C (extend (F := [3,5,13,47,53,61,7669]) C hs (by decide +kernel))
private theorem glue458 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 61510271 ∈ P
  · exact c280 C (incl hs h (by decide))
  · exact glue457 C (excl hs h)
private theorem glue459 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue458 C (extend (F := [3,5,11,13,19,31,79,1259]) C hs (by decide +kernel))
private theorem glue460 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15377567,12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue459 C (extend (F := [3,5,7,11,31]) C hs (by decide +kernel))
private theorem glue461 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [12581357,6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 15377567 ∈ P
  · exact c279 C (incl hs h (by decide))
  · exact glue460 C (excl hs h)
private theorem glue462 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623167,2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 12581357 ∈ P
  · exact c278 C (incl hs h (by decide))
  · exact glue461 C (excl hs h)
private theorem glue463 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9623167 ∈ P
  · exact glue462 C (incl hs h (by decide))
  · exact c287 C (excl hs h)
private theorem glue464 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue463 C (extend (F := [3,5,7,47,131]) C hs (by decide +kernel))
private theorem glue465 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6291437 ∈ P
  · exact c277 C (incl hs h (by decide))
  · exact glue464 C (excl hs h)
private theorem glue466 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3844391,2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue465 C (extend (F := [3,5,7,13,67,113]) C hs (by decide +kernel))
private theorem glue467 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2405791,1281463,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3844391 ∈ P
  · exact c276 C (incl hs h (by decide))
  · exact glue466 C (excl hs h)
private theorem glue468 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact c275 C (incl hs h (by decide))
  · exact glue467 C (excl hs h)
private theorem glue469 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue468 C (extend (F := [3,5,7,59,71,1109]) C hs (by decide +kernel))
private theorem glue470 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [6291437,2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4811581,3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 156018241 ∈ P
  · exact c291 C (incl hs h (by decide))
  · exact c292 C (excl hs h)
private theorem glue471 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [6291437,2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4811581,3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 67108865) : False := by
  exact glue470 C (extend (F := [3,5,7,11,13]) C hs (by decide +kernel))
private theorem glue472 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [6291437,2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4811581,3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 33554433) : False := by
  exact glue471 C (extend (F := [3,47]) C hs (by decide +kernel))
private theorem glue473 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [6291437,2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4811581,3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue472 C (extend (F := [3,19,29,31,37,79]) C hs (by decide +kernel))
private theorem glue474 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [6291437,2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4811581,3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue473 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue475 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [6291437,2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4811581,3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue474 C (extend (F := [3,5,47]) C hs (by decide +kernel))
private theorem glue476 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6290681,4811581,3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6291437 ∈ P
  · exact glue475 C (incl hs h (by decide))
  · exact c293 C (excl hs h)
private theorem glue477 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811581,3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6290681 ∈ P
  · exact c290 C (incl hs h (by decide))
  · exact glue476 C (excl hs h)
private theorem glue478 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 4811581 ∈ P
  · exact c289 C (incl hs h (by decide))
  · exact glue477 C (excl hs h)
private theorem glue479 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3844391,2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue478 C (extend (F := [3,7,13,113]) C hs (by decide +kernel))
private theorem glue480 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3844391 ∈ P
  · exact c288 C (incl hs h (by decide))
  · exact glue479 C (excl hs h)
private theorem glue481 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact glue480 C (incl hs h (by decide))
  · exact c294 C (excl hs h)
private theorem glue482 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1281463,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue481 C (extend (F := [3,5,7,59,71,1109]) C hs (by decide +kernel))
private theorem glue483 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 2096893 ∈ P
  · exact glue469 C (incl hs h (by decide))
  · exact glue482 C (excl hs h)
private theorem glue484 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1281463 ∈ P
  · exact c274 C (incl hs h (by decide))
  · exact glue483 C (excl hs h)
private theorem glue485 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,131071,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue484 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue486 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1281463,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2096893,1048573,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 4811581 ∈ P
  · exact c297 C (incl hs h (by decide))
  · exact c298 C (excl hs h)
private theorem glue487 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1281463,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2096893,1048573,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue486 C (extend (F := [3,5,7,13,113]) C hs (by decide +kernel))
private theorem glue488 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1281463,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1048573,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c296 C (incl hs h (by decide))
  · exact glue487 C (excl hs h)
private theorem glue489 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1281463,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1048573,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact glue488 C (incl hs h (by decide))
  · exact c299 C (excl hs h)
private theorem glue490 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1281463,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1048573,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue489 C (extend (F := [3,7,59,71,1109]) C hs (by decide +kernel))
private theorem glue491 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1281463,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 2096893 ∈ P
  · exact c295 C (incl hs h (by decide))
  · exact glue490 C (excl hs h)
private theorem glue492 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3844391,2405791,2096893,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 4811581 ∈ P
  · exact c301 C (incl hs h (by decide))
  · exact c302 C (excl hs h)
private theorem glue493 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3844391,2405791,2096893,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue492 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue494 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,2096893,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3844391 ∈ P
  · exact glue493 C (incl hs h (by decide))
  · exact c303 C (excl hs h)
private theorem glue495 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,2096893,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c300 C (incl hs h (by decide))
  · exact glue494 C (excl hs h)
private theorem glue496 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact glue495 C (incl hs h (by decide))
  · exact c304 C (excl hs h)
private theorem glue497 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2096893,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue496 C (extend (F := [3,5,7,59,71,1109]) C hs (by decide +kernel))
private theorem glue498 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c305 C (incl hs h (by decide))
  · exact c306 C (excl hs h)
private theorem glue499 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact glue498 C (incl hs h (by decide))
  · exact c307 C (excl hs h)
private theorem glue500 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2096893,1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue499 C (extend (F := [3,5,7,59,71,1109]) C hs (by decide +kernel))
private theorem glue501 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1281463,1048573,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 2096893 ∈ P
  · exact glue497 C (incl hs h (by decide))
  · exact glue500 C (excl hs h)
private theorem glue502 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1281463 ∈ P
  · exact glue491 C (incl hs h (by decide))
  · exact glue501 C (excl hs h)
private theorem glue503 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,262111,131071,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue502 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue504 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048447,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,131071,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact glue485 C (incl hs h (by decide))
  · exact glue503 C (excl hs h)
private theorem glue505 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [47868203,9623161,4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [76985287,6291437,1048447,262111,131071,36037,16381,15583,9397,73,5] 134217729) : False := by
  by_cases h : 164027263 ∈ P
  · exact c310 C (incl hs h (by decide))
  · exact c311 C (excl hs h)
private theorem glue506 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [47868203,9623161,4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [76985287,6291437,1048447,262111,131071,36037,16381,15583,9397,73,5] 67108865) : False := by
  exact glue505 C (extend (F := [3,7,13]) C hs (by decide +kernel))
private theorem glue507 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [47868203,9623161,4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,1048447,262111,131071,36037,16381,15583,9397,73,5] 67108865) : False := by
  by_cases h : 76985287 ∈ P
  · exact c309 C (incl hs h (by decide))
  · exact glue506 C (excl hs h)
private theorem glue508 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [47868203,9623161,4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,1048447,262111,131071,36037,16381,15583,9397,73,5] 33554433) : False := by
  exact glue507 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue509 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,1048447,262111,131071,36037,16381,15583,9397,73,5] 33554433) : False := by
  by_cases h : 47868203 ∈ P
  · exact glue508 C (incl hs h (by decide))
  · exact c312 C (excl hs h)
private theorem glue510 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,1048447,262111,131071,36037,16381,15583,9397,73,5] 16777217) : False := by
  exact glue509 C (extend (F := [3,5,11,13,19,31,43,97,787,1571]) C hs (by decide +kernel))
private theorem glue511 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9623161,4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,1048447,262111,131071,36037,16381,15583,9397,73,5] 8388609) : False := by
  exact glue510 C (extend (F := [3,5,7,11,31,1531]) C hs (by decide +kernel))
private theorem glue512 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,1048447,262111,131071,36037,16381,15583,9397,73,5] 8388609) : False := by
  by_cases h : 9623161 ∈ P
  · exact glue511 C (incl hs h (by decide))
  · exact c313 C (excl hs h)
private theorem glue513 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [6291437,1048447,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  exact glue512 C (extend (F := [3,5,7,13,17,47]) C hs (by decide +kernel))
private theorem glue514 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [4811581,2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 6291437 ∈ P
  · exact c308 C (incl hs h (by decide))
  · exact glue513 C (excl hs h)
private theorem glue515 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,131071,36037,16381,15583,9397,73,5] 4194305) : False := by
  by_cases h : 4811581 ∈ P
  · exact glue514 C (incl hs h (by decide))
  · exact c314 C (excl hs h)
private theorem glue516 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2405791,1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  exact glue515 C (extend (F := [3,5,7,13,61,113]) C hs (by decide +kernel))
private theorem glue517 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,131071,36037,16381,15583,9397,73,5] 2097153) : False := by
  by_cases h : 2405791 ∈ P
  · exact glue516 C (incl hs h (by decide))
  · exact c315 C (excl hs h)
private theorem glue518 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1281463,1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  exact glue517 C (extend (F := [3,5,7,23,59,71,1109]) C hs (by decide +kernel))
private theorem glue519 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1281463 ∈ P
  · exact glue518 C (incl hs h (by decide))
  · exact c316 C (excl hs h)
private theorem glue520 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,131071,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue519 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue521 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,1048447,262111,131071,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1281463 ∈ P
  · exact c317 C (incl hs h (by decide))
  · exact c318 C (excl hs h)
private theorem glue522 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,1048447,262111,131071,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue521 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue523 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048447,262111,131071,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact glue520 C (incl hs h (by decide))
  · exact glue522 C (excl hs h)
private theorem glue524 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,131071,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048447 ∈ P
  · exact glue504 C (incl hs h (by decide))
  · exact glue523 C (excl hs h)
private theorem glue525 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,131071,36037,16381,15583,9397,73,5] 262145) : False := by
  exact glue524 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue526 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,131071,36037,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue525 C (incl hs h (by decide))
  · exact c319 C (excl hs h)
private theorem glue527 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,131071,36037,16381,15583,9397,73,5] 131073) : False := by
  exact glue526 C (extend (F := [3,23,53]) C hs (by decide +kernel))
private theorem glue528 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,36037,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact c273 C (incl hs h (by decide))
  · exact glue527 C (excl hs h)
private theorem glue529 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact c320 C (incl hs h (by decide))
  · exact c321 C (excl hs h)
private theorem glue530 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,36037,16381,15583,9397,73,5] 262145) : False := by
  exact glue529 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue531 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524221,262111,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,36037,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue530 C (incl hs h (by decide))
  · exact c322 C (excl hs h)
private theorem glue532 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,36037,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524221 ∈ P
  · exact glue531 C (incl hs h (by decide))
  · exact c323 C (excl hs h)
private theorem glue533 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,36037,16381,15583,9397,73,5] 131073) : False := by
  exact glue532 C (extend (F := [3,23,53]) C hs (by decide +kernel))
private theorem glue534 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,36037,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact glue533 C (incl hs h (by decide))
  · exact c324 C (excl hs h)
private theorem glue535 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,36037,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 160183 ∈ P
  · exact glue528 C (incl hs h (by decide))
  · exact glue534 C (excl hs h)
private theorem glue536 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,36037,16381,15583,9397,73,5] 65537) : False := by
  exact glue535 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue537 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [75181,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [36037,16381,15583,9397,73,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact glue447 C (incl hs h (by decide))
  · exact glue536 C (excl hs h)
private theorem glue538 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1281463 ∈ P
  · exact c325 C (incl hs h (by decide))
  · exact c326 C (excl hs h)
private theorem glue539 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [1048573,524287,524221,262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue538 C (extend (F := [3,5,13,17]) C hs (by decide +kernel))
private theorem glue540 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,75181,36037,16381,15583,9397,73,5] 1048577) : False := by
  by_cases h : 1281463 ∈ P
  · exact c327 C (incl hs h (by decide))
  · exact c328 C (excl hs h)
private theorem glue541 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,75181,36037,16381,15583,9397,73,5] 524289) : False := by
  exact glue540 C (extend (F := [3,5,13,17]) C hs (by decide +kernel))
private theorem glue542 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact glue539 C (incl hs h (by decide))
  · exact glue541 C (excl hs h)
private theorem glue543 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,524221,262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 262145) : False := by
  exact glue542 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue544 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524221,262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue543 C (incl hs h (by decide))
  · exact c329 C (excl hs h)
private theorem glue545 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524221,75181,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact c330 C (incl hs h (by decide))
  · exact c331 C (excl hs h)
private theorem glue546 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524221,75181,36037,16381,15583,9397,73,5] 262145) : False := by
  exact glue545 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue547 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [524221,75181,36037,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue546 C (incl hs h (by decide))
  · exact c332 C (excl hs h)
private theorem glue548 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524221 ∈ P
  · exact glue544 C (incl hs h (by decide))
  · exact glue547 C (excl hs h)
private theorem glue549 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [262111,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 131073) : False := by
  exact glue548 C (extend (F := [3,11,23]) C hs (by decide +kernel))
private theorem glue550 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,75181,36037,16381,15583,9397,73,5] 524289) : False := by
  by_cases h : 1048447 ∈ P
  · exact c333 C (incl hs h (by decide))
  · exact c334 C (excl hs h)
private theorem glue551 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,75181,36037,16381,15583,9397,73,5] 262145) : False := by
  exact glue550 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue552 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,75181,36037,16381,15583,9397,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue551 C (incl hs h (by decide))
  · exact c335 C (excl hs h)
private theorem glue553 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [262111,75181,36037,16381,15583,9397,73,5] 131073) : False := by
  exact glue552 C (extend (F := [3,11,23]) C hs (by decide +kernel))
private theorem glue554 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [160183,131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 262111 ∈ P
  · exact glue549 C (incl hs h (by decide))
  · exact glue553 C (excl hs h)
private theorem glue555 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 160183 ∈ P
  · exact glue554 C (incl hs h (by decide))
  · exact c336 C (excl hs h)
private theorem glue556 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [131071,37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 65537) : False := by
  exact glue555 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue557 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,75181,36037,16381,15583,9397,73,5] 131073) : False := by
  by_cases h : 160183 ∈ P
  · exact c337 C (incl hs h (by decide))
  · exact c338 C (excl hs h)
private theorem glue558 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,75181,36037,16381,15583,9397,73,5] 65537) : False := by
  exact glue557 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue559 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [75181,36037,16381,15583,9397,73,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact glue556 C (incl hs h (by decide))
  · exact glue558 C (excl hs h)
private theorem glue560 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [36037,16381,15583,9397,73,5] 65537) : False := by
  by_cases h : 75181 ∈ P
  · exact glue537 C (incl hs h (by decide))
  · exact glue559 C (excl hs h)
private theorem glue561 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37591,20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [36037,16381,15583,9397,73,5] 32769) : False := by
  exact glue560 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue562 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [36037,16381,15583,9397,73,5] 32769) : False := by
  by_cases h : 37591 ∈ P
  · exact glue561 C (incl hs h (by decide))
  · exact c339 C (excl hs h)
private theorem glue563 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,15583,9397,73,5] 32769) : False := by
  by_cases h : 36037 ∈ P
  · exact glue269 C (incl hs h (by decide))
  · exact glue562 C (excl hs h)
private theorem glue564 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,15583,9397,73,5] 16385) : False := by
  exact glue563 C (extend (F := [3,7,19]) C hs (by decide +kernel))
private theorem glue565 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,15583,9397,73,5] 16385) : False := by
  by_cases h : 20023 ∈ P
  · exact glue564 C (incl hs h (by decide))
  · exact c340 C (excl hs h)
private theorem glue566 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [16381,15583,9397,73,5] 8193) : False := by
  exact glue565 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue567 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15583,9397,73,5] 8193) : False := by
  by_cases h : 16381 ∈ P
  · exact glue152 C (incl hs h (by decide))
  · exact glue566 C (excl hs h)
private theorem glue568 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [9397,73,5] 8193) : False := by
  by_cases h : 15583 ∈ P
  · exact glue102 C (incl hs h (by decide))
  · exact glue567 C (excl hs h)
private theorem glue569 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [73,5] 8193) : False := by
  by_cases h : 9397 ∈ P
  · exact c15 C (incl hs h (by decide))
  · exact glue568 C (excl hs h)
private theorem glue570 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [8191,2503,487,313,157,127,61,37,31,3,7,13,19,79] [73,5] 4097) : False := by
  exact glue569 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue571 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [11967743,4811263,3145721,2562943,1994623,1048573,160183,131071,18793,8191,73,5] 8388609) : False := by
  by_cases h : 14433791 ∈ P
  · exact c350 C (incl hs h (by decide))
  · exact c351 C (excl hs h)
private theorem glue572 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811263,3145721,2562943,1994623,1048573,160183,131071,18793,8191,73,5] 8388609) : False := by
  by_cases h : 11967743 ∈ P
  · exact c349 C (incl hs h (by decide))
  · exact glue571 C (excl hs h)
private theorem glue573 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [4811263,3145721,2562943,1994623,1048573,160183,131071,18793,8191,73,5] 4194305) : False := by
  exact glue572 C (extend (F := [3,5,23,47,1609]) C hs (by decide +kernel))
private theorem glue574 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1994623,1048573,160183,131071,18793,8191,73,5] 4194305) : False := by
  by_cases h : 4811263 ∈ P
  · exact c348 C (incl hs h (by decide))
  · exact glue573 C (excl hs h)
private theorem glue575 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [3145721,2562943,1994623,1048573,160183,131071,18793,8191,73,5] 2097153) : False := by
  exact glue574 C (extend (F := [3,5,13,23]) C hs (by decide +kernel))
private theorem glue576 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [2562943,1994623,1048573,160183,131071,18793,8191,73,5] 2097153) : False := by
  by_cases h : 3145721 ∈ P
  · exact c347 C (incl hs h (by decide))
  · exact glue575 C (excl hs h)
private theorem glue577 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1994623,1048573,160183,131071,18793,8191,73,5] 2097153) : False := by
  by_cases h : 2562943 ∈ P
  · exact c346 C (incl hs h (by decide))
  · exact glue576 C (excl hs h)
private theorem glue578 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1994623,1048573,160183,131071,18793,8191,73,5] 1048577) : False := by
  exact glue577 C (extend (F := [3,5,7,11,71,521]) C hs (by decide +kernel))
private theorem glue579 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,160183,131071,18793,8191,73,5] 1048577) : False := by
  by_cases h : 1994623 ∈ P
  · exact c345 C (incl hs h (by decide))
  · exact glue578 C (excl hs h)
private theorem glue580 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [1048573,160183,131071,18793,8191,73,5] 524289) : False := by
  exact glue579 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue581 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,18793,8191,73,5] 524289) : False := by
  by_cases h : 1048573 ∈ P
  · exact c344 C (incl hs h (by decide))
  · exact glue580 C (excl hs h)
private theorem glue582 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [524287,20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,18793,8191,73,5] 262145) : False := by
  exact glue581 C (extend (F := [3,5,13]) C hs (by decide +kernel))
private theorem glue583 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,18793,8191,73,5] 262145) : False := by
  by_cases h : 524287 ∈ P
  · exact glue582 C (incl hs h (by decide))
  · exact c352 C (excl hs h)
private theorem glue584 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [160183,131071,18793,8191,73,5] 131073) : False := by
  exact glue583 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue585 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,18793,8191,73,5] 131073) : False := by
  by_cases h : 160183 ∈ P
  · exact c343 C (incl hs h (by decide))
  · exact glue584 C (excl hs h)
private theorem glue586 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,18793,8191,73,5] 65537) : False := by
  exact glue585 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue587 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [18793,8191,73,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact c342 C (incl hs h (by decide))
  · exact glue586 C (excl hs h)
private theorem glue588 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [18793,8191,73,5] 32769) : False := by
  exact glue587 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue589 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [18793,8191,73,5] 16385) : False := by
  exact glue588 C (extend (F := [5,7]) C hs (by decide +kernel))
private theorem glue590 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [18793,8191,73,5] 16385) : False := by
  by_cases h : 20023 ∈ P
  · exact glue589 C (incl hs h (by decide))
  · exact c353 C (excl hs h)
private theorem glue591 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [8191,73,5] 16385) : False := by
  by_cases h : 18793 ∈ P
  · exact c341 C (incl hs h (by decide))
  · exact glue590 C (excl hs h)
private theorem glue592 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [15583,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [8191,73,5] 8193) : False := by
  exact glue591 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue593 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,18793,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,15583,8191,73,5] 131073) : False := by
  by_cases h : 150343 ∈ P
  · exact c355 C (incl hs h (by decide))
  · exact c356 C (excl hs h)
private theorem glue594 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,18793,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [131071,15583,8191,73,5] 65537) : False := by
  exact glue593 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue595 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,18793,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15583,8191,73,5] 65537) : False := by
  by_cases h : 131071 ∈ P
  · exact c354 C (incl hs h (by decide))
  · exact glue594 C (excl hs h)
private theorem glue596 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,18793,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15583,8191,73,5] 32769) : False := by
  exact glue595 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue597 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [20023,18793,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15583,8191,73,5] 16385) : False := by
  exact glue596 C (extend (F := [3,7]) C hs (by decide +kernel))
private theorem glue598 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [18793,9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15583,8191,73,5] 16385) : False := by
  by_cases h : 20023 ∈ P
  · exact glue597 C (incl hs h (by decide))
  · exact c357 C (excl hs h)
private theorem glue599 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15583,8191,73,5] 16385) : False := by
  by_cases h : 18793 ∈ P
  · exact glue598 C (incl hs h (by decide))
  · exact c358 C (excl hs h)
private theorem glue600 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [15583,8191,73,5] 8193) : False := by
  exact glue599 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue601 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [9397,2503,487,313,157,127,61,37,31,3,7,13,19,79] [8191,73,5] 8193) : False := by
  by_cases h : 15583 ∈ P
  · exact glue592 C (incl hs h (by decide))
  · exact glue600 C (excl hs h)
private theorem glue602 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2503,487,313,157,127,61,37,31,3,7,13,19,79] [8191,73,5] 8193) : False := by
  by_cases h : 9397 ∈ P
  · exact glue601 C (incl hs h (by decide))
  · exact c359 C (excl hs h)
private theorem glue603 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2503,487,313,157,127,61,37,31,3,7,13,19,79] [8191,73,5] 4097) : False := by
  exact glue602 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue604 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2503,487,313,157,127,61,37,31,3,7,13,19,79] [73,5] 4097) : False := by
  by_cases h : 8191 ∈ P
  · exact glue570 C (incl hs h (by decide))
  · exact glue603 C (excl hs h)
private theorem glue605 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [2503,487,313,157,127,61,37,31,3,7,13,19,79] [73,5] 2049) : False := by
  exact glue604 C (extend (F := [3,5,17]) C hs (by decide +kernel))
private theorem glue606 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [487,313,157,127,61,37,31,3,7,13,19,79] [2503,73,5] 4097) : False := by
  by_cases h : 8191 ∈ P
  · exact c360 C (incl hs h (by decide))
  · exact c361 C (excl hs h)
private theorem glue607 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [487,313,157,127,61,37,31,3,7,13,19,79] [2503,73,5] 2049) : False := by
  exact glue606 C (extend (F := [3,5,17]) C hs (by decide +kernel))
private theorem glue608 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [487,313,157,127,61,37,31,3,7,13,19,79] [73,5] 2049) : False := by
  by_cases h : 2503 ∈ P
  · exact glue605 C (incl hs h (by decide))
  · exact glue607 C (excl hs h)
private theorem glue609 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [487,313,157,127,61,37,31,3,7,13,19,79] [73,5] 1025) : False := by
  exact glue608 C (extend (F := [3,7,23]) C hs (by decide +kernel))
private theorem glue610 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [487,313,157,127,61,37,31,3,7,13,19,79] [73,5] 513) : False := by
  exact glue609 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue611 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [487,313,157,127,61,37,31,3,7,13,19,79] [73,5] 257) : False := by
  exact glue610 C (extend (F := [3,5,7]) C hs (by decide +kernel))
private theorem glue612 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [313,157,127,61,37,31,3,7,13,19,79] [73,5] 257) : False := by
  by_cases h : 487 ∈ P
  · exact glue611 C (incl hs h (by decide))
  · exact c362 C (excl hs h)
private theorem glue613 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,127,61,37,31,3,7,13,19,79] [73,5] 257) : False := by
  by_cases h : 313 ∈ P
  · exact glue612 C (incl hs h (by decide))
  · exact c363 C (excl hs h)
private theorem glue614 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [157,127,61,37,31,3,7,13,19,79] [73,5] 129) : False := by
  exact glue613 C (extend (F := [3,11]) C hs (by decide +kernel))
private theorem glue615 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [127,61,37,31,3,7,13,19,79] [73,5] 129) : False := by
  by_cases h : 157 ∈ P
  · exact glue614 C (incl hs h (by decide))
  · exact c364 C (excl hs h)
private theorem glue616 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [127,61,37,31,3,7,13,19,79] [73,5] 65) : False := by
  exact glue615 C (extend (F := [11]) C hs (by decide +kernel))
private theorem glue617 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [61,37,31,3,7,13,19,79] [73,5] 65) : False := by
  by_cases h : 127 ∈ P
  · exact glue616 C (incl hs h (by decide))
  · exact c365 C (excl hs h)
private theorem glue618 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [61,37,31,3,7,13,19,79] [5] 65) : False := by
  by_cases h : 73 ∈ P
  · exact glue25 C (incl hs h (by decide))
  · exact glue617 C (excl hs h)
private theorem glue619 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [61,37,31,3,7,13,19,79] [5] 33) : False := by
  exact glue618 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue620 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37,31,3,7,13,19,79] [5] 33) : False := by
  by_cases h : 61 ∈ P
  · exact glue619 C (incl hs h (by decide))
  · exact c366 C (excl hs h)
private theorem glue621 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,3,7,13,19,79] [37,5] 33) : False := by
  by_cases h : 61 ∈ P
  · exact c367 C (incl hs h (by decide))
  · exact c368 C (excl hs h)
private theorem glue622 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,3,7,13,19,79] [5] 33) : False := by
  by_cases h : 37 ∈ P
  · exact glue620 C (incl hs h (by decide))
  · exact glue621 C (excl hs h)
private theorem glue623 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,3,7,13,19,79] [5] 17) : False := by
  exact glue622 C (extend (F := []) C hs (by decide +kernel))
private theorem glue624 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,7,13,19,79] [5] 17) : False := by
  by_cases h : 31 ∈ P
  · exact glue623 C (incl hs h (by decide))
  · exact c369 C (excl hs h)
private theorem glue625 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,7,13,19,79] [5] 9) : False := by
  exact glue624 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue626 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,7,13,19,79] [5] 5) : False := by
  exact glue625 C (extend (F := []) C hs (by decide +kernel))
private theorem glue627 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,7,13,19,79] [5] 3) : False := by
  exact glue626 C (extend (F := []) C hs (by decide +kernel))

theorem impossible {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h5 : 5 ∉ P)
    (h : ∀ p ∈ ([3,7,13,19,79] : List ℕ), p ∈ P) : False := by
  apply glue627 C
  refine ⟨h, by decide, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact h5
  · intro p hp hl
    have := (C.hP p hp).1.two_le
    have := (C.hP p hp).2
    omega

theorem joint_bound : ∃ A : ℕ, ∀ m : ℕ, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 5 ∉ P → 2 ^ 19 ∣ m →
    3 ∈ P → 7 ∈ P → 13 ∈ P → 19 ∈ P → 79 ∈ P →
    (∀ p ∈ P, 3 ∣ p + 1 → 1000000 ≤ p) →
    (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p →
    m ≤ A := by
  refine ⟨63, ?_⟩
  intro m P hP h5 _ h3 h7 h13 h19 h79 hlarge E
  by_contra hl
  apply impossible (context_of_balance hP E h5 (by omega) hlarge) h5
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
#print axioms impossible
#print axioms joint_bound
end UnitaryJoint.Full
