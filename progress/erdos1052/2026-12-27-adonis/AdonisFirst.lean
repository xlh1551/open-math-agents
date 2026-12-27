import AdonisHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open FiveNoFive FiveSuccessorCatalog

def adoFirstP : ℕ := 1 + 12 * 2517907 * 3^374
def adoFirstE : ℕ := adoFirstP * (3 * adoFirstP - 2)
def adoFirstH : ℕ := 527474727224072537174357326259475555118802770787009826283344706868044002104842935337698469520760185978724759641247164155675071685534709826344169359550688578577536658043384085141305703169444878726760314190324119312840923917785069889803346103425703290236394124406775232623185482233098637991705995166253189254664697309184421290877155639725907365558093106888631522248175661069

def adoFirstList : List ℕ :=
  [13,3,107,7,3,19,5,3,4703,2677,3,5,503,3,233,59,
   3,7,11,3,5023,5,3,109,7,3,5,0,3,11,17,3,
   757,23087,3,2927,5,3,7,13,3,5,103,3,23,7,3,17,
   0,3,601,5,3,37,0,3,5,241,3,7,89,3,11,0,
   3,13,5,3,29,0,3,5,47,3,53,31,3,71,13,3,
   7,5,3,0,11,3,5,7,3,0,23,3,0,191,3,11,
   5,3,17,0,3,5,0,3,13,149,3,61,7,3]

theorem ado_first_check : adoCheck 1236 adoFirstH adoFirstList=true := by
  decide +kernel

theorem ado_first_endpoints :
    adoFirstH%4=1 ∧ 13*1248+160+256≤adoFirstE ∧
    4*adoFirstH+1248+256≤adoFirstE+16*adoFirstList.length ∧
    adoFirstE+256+1<4*adoFirstH+16 ∧
    2^1236+256≤adoFirstE ∧ adoFirstE+256<2^1237 := by
  decide +kernel

theorem ado_first_interval {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (free : CamelliaFree n S d)
    (left : adoFirstE≤padicValNat 2 n+256)
    (right : padicValNat 2 n≤adoFirstE+256) :
    4*bayHeight d+1248≤padicValNat 2 n ∧
    Nat.log 2 (padicValNat 2 n)=1236 ∧
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨phase,large,lo,hi,bottom,top⟩ := ado_first_endpoints
  have height := ado_height (T:=1248) D free ado_first_check phase
    (by omega) (by omega) (by omega)
  have lower := Nat.le_log_of_pow_le (by decide : 1<2)
    (show 2^1236≤padicValNat 2 n by omega)
  have upper := Nat.log_lt_of_lt_pow (show padicValNat 2 n≠0 by omega) (right.trans_lt top)
  exact ⟨height,by omega,by omega⟩

#print axioms ado_first_check
#print axioms ado_first_endpoints
#print axioms ado_first_interval

end FiveSeedForest
