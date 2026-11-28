import CoverCase01
import CoverCase02
import CoverCase03
import CoverCase04
import CoverCase05
import CoverCase06
import CoverCase07
import CoverCase08
import CoverCase09
import CoverCase10
import CoverCase11
import CoverCase12
import CoverCase13
import CoverCase14
import CoverCase15
import CoverCase16
import CoverCase17
import CoverCase18
import CoverCase19
import CoverCase20
import CoverCase21
import CoverCase22
import CoverCase23
import CoverCase24
import CoverCase25
import CoverCase26
import CoverCase27
import CoverCase28
import CoverCase29
import CoverCase30
import CoverCase31
import CoverCase32
import CoverCase33
import CoverCase34
import CoverCase35
import CoverCase36
import CoverCase37
import CoverCase38
import CoverCase39
import CoverCase40
import CoverCase41
import CoverCase42
import CoverCase43
import CoverCase44
import CoverCase45
import CoverCase46
import CoverCase47
import CoverCase48
import CoverCase49
import CoverTree
namespace Erdos1189.Enumeration
section Certificates
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000
set_option Elab.async false

private theorem joinExtend (w n lo k : ℕ) (pre : List ℕ) (a b : List (List ℕ))
    (left : extend w n (lo+1) k (lo::pre) = a)
    (right : extend w n (lo+1) (k+1) pre = b) :
    extend w (n+1) lo (k+1) pre = a ++ b := by
  change extend w n (lo+1) k (lo::pre) ++ extend w n (lo+1) (k+1) pre = a ++ b
  rw [left, right]

theorem scan_2_3_from_7 : extend 32 10 7 3 [3,2] = [] := joinExtend 32 9 7 2 [3,2] [] [] scan_2_3_7_from_8 scan_2_3_from_8
theorem scan_2_3_from_6 : extend 32 11 6 3 [3,2] = [] := joinExtend 32 10 6 2 [3,2] [] [] scan_2_3_6_from_7 scan_2_3_from_7
theorem scan_2_3_from_5 : extend 32 12 5 3 [3,2] = [] := joinExtend 32 11 5 2 [3,2] [] [] scan_2_3_5_from_6 scan_2_3_from_6
theorem scan_2_3_from_4 : extend 32 13 4 3 [3,2] = [[2,3,4,6,12]] := joinExtend 32 12 4 2 [3,2] [[2,3,4,6,12]] [] scan_2_3_4_from_5 scan_2_3_from_5
theorem scan_2_4_from_7 : extend 32 10 7 3 [4,2] = [] := joinExtend 32 9 7 2 [4,2] [] [] scan_2_4_7_from_8 scan_2_4_from_8
theorem scan_2_4_from_6 : extend 32 11 6 3 [4,2] = [] := joinExtend 32 10 6 2 [4,2] [] [] scan_2_4_6_from_7 scan_2_4_from_7
theorem scan_2_4_from_5 : extend 32 12 5 3 [4,2] = [] := joinExtend 32 11 5 2 [4,2] [] [] scan_2_4_5_from_6 scan_2_4_from_6
theorem scan_2_5_from_7 : extend 32 10 7 3 [5,2] = [] := joinExtend 32 9 7 2 [5,2] [] [] scan_2_5_7_from_8 scan_2_5_from_8
theorem scan_2_5_from_6 : extend 32 11 6 3 [5,2] = [] := joinExtend 32 10 6 2 [5,2] [] [] scan_2_5_6_from_7 scan_2_5_from_7
theorem scan_2_6_from_7 : extend 32 10 7 3 [6,2] = [] := joinExtend 32 9 7 2 [6,2] [] [] scan_2_6_7_from_8 scan_2_6_from_8
theorem scan_2_from_8 : extend 32 9 8 4 [2] = [] := joinExtend 32 8 8 3 [2] [] [] scan_2_8_from_9 scan_2_from_9
theorem scan_2_from_7 : extend 32 10 7 4 [2] = [] := joinExtend 32 9 7 3 [2] [] [] scan_2_7_from_8 scan_2_from_8
theorem scan_2_from_6 : extend 32 11 6 4 [2] = [] := joinExtend 32 10 6 3 [2] [] [] scan_2_6_from_7 scan_2_from_7
theorem scan_2_from_5 : extend 32 12 5 4 [2] = [] := joinExtend 32 11 5 3 [2] [] [] scan_2_5_from_6 scan_2_from_6
theorem scan_2_from_4 : extend 32 13 4 4 [2] = [] := joinExtend 32 12 4 3 [2] [] [] scan_2_4_from_5 scan_2_from_5
theorem scan_2_from_3 : extend 32 14 3 4 [2] = [[2,3,4,6,12]] := joinExtend 32 13 3 3 [2] [[2,3,4,6,12]] [] scan_2_3_from_4 scan_2_from_4
theorem scan_3_4_from_7 : extend 32 10 7 3 [4,3] = [] := joinExtend 32 9 7 2 [4,3] [] [] scan_3_4_7_from_8 scan_3_4_from_8
theorem scan_3_4_from_6 : extend 32 11 6 3 [4,3] = [] := joinExtend 32 10 6 2 [4,3] [] [] scan_3_4_6_from_7 scan_3_4_from_7
theorem scan_3_4_from_5 : extend 32 12 5 3 [4,3] = [] := joinExtend 32 11 5 2 [4,3] [] [] scan_3_4_5_from_6 scan_3_4_from_6
theorem scan_3_5_from_7 : extend 32 10 7 3 [5,3] = [] := joinExtend 32 9 7 2 [5,3] [] [] scan_3_5_7_from_8 scan_3_5_from_8
theorem scan_3_5_from_6 : extend 32 11 6 3 [5,3] = [] := joinExtend 32 10 6 2 [5,3] [] [] scan_3_5_6_from_7 scan_3_5_from_7
theorem scan_3_6_from_7 : extend 32 10 7 3 [6,3] = [] := joinExtend 32 9 7 2 [6,3] [] [] scan_3_6_7_from_8 scan_3_6_from_8
theorem scan_3_from_8 : extend 32 9 8 4 [3] = [] := joinExtend 32 8 8 3 [3] [] [] scan_3_8_from_9 scan_3_from_9
theorem scan_3_from_7 : extend 32 10 7 4 [3] = [] := joinExtend 32 9 7 3 [3] [] [] scan_3_7_from_8 scan_3_from_8
theorem scan_3_from_6 : extend 32 11 6 4 [3] = [] := joinExtend 32 10 6 3 [3] [] [] scan_3_6_from_7 scan_3_from_7
theorem scan_3_from_5 : extend 32 12 5 4 [3] = [] := joinExtend 32 11 5 3 [3] [] [] scan_3_5_from_6 scan_3_from_6
theorem scan_3_from_4 : extend 32 13 4 4 [3] = [] := joinExtend 32 12 4 3 [3] [] [] scan_3_4_from_5 scan_3_from_5
theorem scan_4_5_from_7 : extend 32 10 7 3 [5,4] = [] := joinExtend 32 9 7 2 [5,4] [] [] scan_4_5_7_from_8 scan_4_5_from_8
theorem scan_4_5_from_6 : extend 32 11 6 3 [5,4] = [] := joinExtend 32 10 6 2 [5,4] [] [] scan_4_5_6_from_7 scan_4_5_from_7
theorem scan_4_6_from_7 : extend 32 10 7 3 [6,4] = [] := joinExtend 32 9 7 2 [6,4] [] [] scan_4_6_7_from_8 scan_4_6_from_8
theorem scan_4_from_8 : extend 32 9 8 4 [4] = [] := joinExtend 32 8 8 3 [4] [] [] scan_4_8_from_9 scan_4_from_9
theorem scan_4_from_7 : extend 32 10 7 4 [4] = [] := joinExtend 32 9 7 3 [4] [] [] scan_4_7_from_8 scan_4_from_8
theorem scan_4_from_6 : extend 32 11 6 4 [4] = [] := joinExtend 32 10 6 3 [4] [] [] scan_4_6_from_7 scan_4_from_7
theorem scan_4_from_5 : extend 32 12 5 4 [4] = [] := joinExtend 32 11 5 3 [4] [] [] scan_4_5_from_6 scan_4_from_6
theorem scan_5_6_from_7 : extend 32 10 7 3 [6,5] = [] := joinExtend 32 9 7 2 [6,5] [] [] scan_5_6_7_from_8 scan_5_6_from_8
theorem scan_5_from_8 : extend 32 9 8 4 [5] = [] := joinExtend 32 8 8 3 [5] [] [] scan_5_8_from_9 scan_5_from_9
theorem scan_5_from_7 : extend 32 10 7 4 [5] = [] := joinExtend 32 9 7 3 [5] [] [] scan_5_7_from_8 scan_5_from_8
theorem scan_5_from_6 : extend 32 11 6 4 [5] = [] := joinExtend 32 10 6 3 [5] [] [] scan_5_6_from_7 scan_5_from_7
theorem scan_6_from_8 : extend 32 9 8 4 [6] = [] := joinExtend 32 8 8 3 [6] [] [] scan_6_8_from_9 scan_6_from_9
theorem scan_6_from_7 : extend 32 10 7 4 [6] = [] := joinExtend 32 9 7 3 [6] [] [] scan_6_7_from_8 scan_6_from_8
theorem scan_7_from_8 : extend 32 9 8 4 [7] = [] := joinExtend 32 8 8 3 [7] [] [] scan_7_8_from_9 scan_7_from_9
theorem scan__from_8 : extend 32 9 8 5 [] = [] := joinExtend 32 8 8 4 [] [] [] scan_8_from_9 scan__from_9
theorem scan__from_7 : extend 32 10 7 5 [] = [] := joinExtend 32 9 7 4 [] [] [] scan_7_from_8 scan__from_8
theorem scan__from_6 : extend 32 11 6 5 [] = [] := joinExtend 32 10 6 4 [] [] [] scan_6_from_7 scan__from_7
theorem scan__from_5 : extend 32 12 5 5 [] = [] := joinExtend 32 11 5 4 [] [] [] scan_5_from_6 scan__from_6
theorem scan__from_4 : extend 32 13 4 5 [] = [] := joinExtend 32 12 4 4 [] [] [] scan_4_from_5 scan__from_5
theorem scan__from_3 : extend 32 14 3 5 [] = [] := joinExtend 32 13 3 4 [] [] [] scan_3_from_4 scan__from_4
theorem fiveExtension : extend 32 15 2 5 [] = [[2,3,4,6,12]] := joinExtend 32 14 2 4 [] [[2,3,4,6,12]] [] scan_2_from_3 scan__from_3
end Certificates
#print axioms fiveExtension
end Erdos1189.Enumeration
