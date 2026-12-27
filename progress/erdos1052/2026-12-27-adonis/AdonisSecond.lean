import AdonisHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open FiveNoFive FiveSuccessorCatalog

def adoSecondP : ℕ := 1 + 24 * 6507 * 3^374
def adoSecondE : ℕ := adoSecondP * (7 * ((adoSecondP - 1) / 2) + 1)
def adoSecondH : ℕ := 16439578571897507541744704018570839092051010587044206462846039813483996956119358927726656498284031360354407133729378400990265131140871123506566995594722766018890740996584776228521906895779047141544000400983728555240976483315220090447396300077446558490117536842412866255987188689624627979253995209891491204727509550224837430357787809767218730806200280634960564860619225

def adoSecondList : List ℕ :=
  [5,41,3,0,61,3,47,17,3,7,5,3,211,11551,3,5,
   7,3,311,19,3,0,13,3,17,5,3,11,23,3,5,31699,
   3,31,0,3,229,7,3,0,5,3,41,67,3,5,0,3,
   13,11,3,7,409,3,5059,5,3,19,7,3,5,13,3,0,
   31,3,0,13121,3,37,5,3,7,43,3,5,19,3,2861,7,
   3,1877,11,3,709,5,3,13,0,3,5,0,3,7,0,3,
   367,23,3,70607,5,3,151,1373,3,5,37,3,743,17,3,0,
   0,3,7,5,3,191,461,3,5,7,3,613,41,3,11,257,
   3,39439,5,3,0,19,3,5,23687,3,29,13,3,26227,7,3,
   0,5,3,47,11,3,5,2551,3,5563,0,3,7,31,3,11,
   5,3,3067,7,3,5,23,3,599,227,3,19,0,3,163,5,
   3,7,13,3,5,11,3,0,7,3,0,61,3,23,5,3,
   11,0,3,5,29,3,7,0,3,137,43,3,13,5,3,0,
   0,3,5,17,3,0,11,3,0,13,3,7,5,3,0,211]

theorem ado_second_check : adoCheck 1221 adoSecondH adoSecondList=true := by
  decide +kernel

theorem ado_second_endpoints :
    adoSecondH%4=1 ∧ 13*2560+160+512≤adoSecondE ∧
    4*adoSecondH+2560+512≤adoSecondE+16*adoSecondList.length ∧
    adoSecondE+512+1<4*adoSecondH+16 ∧
    2^1221+512≤adoSecondE ∧ adoSecondE+512<2^1222 := by
  decide +kernel

theorem ado_second_interval {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (free : CamelliaFree n S d)
    (left : adoSecondE≤padicValNat 2 n+512)
    (right : padicValNat 2 n≤adoSecondE+512) :
    4*bayHeight d+2560≤padicValNat 2 n ∧
    Nat.log 2 (padicValNat 2 n)=1221 ∧
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨phase,large,lo,hi,bottom,top⟩ := ado_second_endpoints
  have height := ado_height (T:=2560) D free ado_second_check phase
    (by omega) (by omega) (by omega)
  have lower := Nat.le_log_of_pow_le (by decide : 1<2)
    (show 2^1221≤padicValNat 2 n by omega)
  have upper := Nat.log_lt_of_lt_pow (show padicValNat 2 n≠0 by omega) (right.trans_lt top)
  exact ⟨height,by omega,by omega⟩

#print axioms ado_second_check
#print axioms ado_second_endpoints
#print axioms ado_second_interval

end FiveSeedForest
