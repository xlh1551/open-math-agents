import BetulaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem crn_line (R : BtlRun e d u g m t f x q a) (lo : a+1≤k)
    (deep : k≤m) (hi : k≤2*a+2) :
    jsnBottom q m k+pavC d (k-1)+1=3*2^(k-2) := by
  have tp := R.tp
  have lb := R.lb
  have ub := R.ub
  induction k,lo using Nat.le_induction with
  | base =>
    exact spn_persist R.bad R.main R.head (by omega) (by omega)
      le_rfl (by omega) deep (by omega)
  | succ k lo ih =>
    have prev := ih (by omega) (by omega)
    rcases spn_pair R.bad R.main R.before (by omega : 2≤k+1)
      (by omega) hi deep with hit|one
    · exact hit
    by_cases edge : k+1=2*a+2 ∧ k+1<m
    · exact (spn_outer R.bad R.main R.before (by omega) (by omega)
        edge.1 edge.2 (by omega)).elim
    obtain ⟨cz,yz⟩ := spn_double R.bad R.main R.before (by omega) (by omega)
      (by omega) deep (by omega) (by omega)
    rw [show k+1-1=k by omega] at one cz
    have turn := spn_step R.bad R.main (by omega) (by omega) deep prev (by omega)
    omega

def crnB (d a i : ℕ) := 2^i-1-rdoU d a i

theorem crn_top (R : BtlRun e d u g m t f x q a) (deep : a+1+i≤m) :
    jsnTop d (bayWidth d) (bayHeight d) (a+i)+1+crnB d a i=2^i*(2^a+1) ∧
    crnB d a i<2^i := by
  have sz := R.size
  obtain ⟨r,eq,lt⟩ := spn_above
    (show (2^bayWidth d-d)/2^(bayWidth d-bayHeight d-a)=2^a from R.before)
    (by omega : a≤a+i) (by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (a+i)=2^(a+i)+r at eq
  rw [show a+i-a=i by omega] at lt
  unfold crnB rdoU
  rw [mul_add,mul_one,←pow_add,add_comm i a]
  omega

theorem crn_shift (R : BtlRun e d u g m t f x q a) (lo : t-1≤k) (deep : k≤m) :
    pavY d m k+2^(k-2)=2^(k+1-t)*((d-1)/2^u)+jsnBottom q m k := by
  have tp := R.tp
  have off := R.main.offset
  have ux := R.main.ux
  have base := cms_shift R.main
  rw [R.low] at base
  have lift := congrArg (2^(k+1-t)*·) base
  rw [mul_add,mul_add,←pow_add 2 _ (t-3),show k+1-t+(t-3)=k-2 by omega] at lift
  have shift := nerine_shift R.main.main (show bayWidth d-x=m-k+(k+1-t) by omega)
  unfold jsnBottom pavY
  omega

theorem crn_repr (R : BtlRun e d u g m t f x q a) (ip : i≤a+1) (deep : a+1+i≤m) :
    jsnTop d (bayWidth d) (bayHeight d) (a+i)+1+crnB d a i=2^i*(2^a+1) ∧
    pavY d m (a+1+i)+1+crnB d a i=2^i*(8*((d-1)/2^u)+1) ∧
    jsnBottom q m (a+1+i)+1+crnB d a i=2^(a+i-1)+2^i := by
  have tp := R.tp
  have eq := (btl_survive R).2.1
  have top := (crn_top R deep).1
  refine ⟨top,?_⟩
  have line := crn_line R (by omega) deep (by omega)
  rw [show a+1+i-1=a+i by omega,show a+1+i-2=a+i-1 by omega] at line
  have sum := pav_sum R.bad R.main (by omega : a+i≤m)
  have pow : 2^(a+i)=2*2^(a+i-1) := by rw [←pow_succ',show a+i-1+1=a+i by omega]
  rw [pow_succ'] at sum
  rw [mul_add,mul_one,←pow_add,add_comm i a] at top
  have sh := crn_shift R (by omega) deep
  rw [show a+1+i-2=a+i-1 by omega,show a+1+i+1-t=i+3 by omega,pow_add 2 i 3,
    show (2:ℕ)^3=8 by decide,mul_assoc] at sh
  rw [mul_add,mul_one]
  omega

theorem crn_child (R : BtlRun e d u g m t f x q a) (deep : a+1+(i+1)≤m) :
    crnB d a (i+1)=2*crnB d a i ∨ crnB d a (i+1)=2*crnB d a i+1 := by
  have sz := R.size
  have lo := (crn_top R (by omega : a+1+i≤m)).1
  have hi := (crn_top R deep).1
  rw [pow_succ' 2 i,mul_assoc,←add_assoc a i 1] at hi
  obtain ⟨b,bb,bit⟩ := jsn_child (y:=2^bayWidth d-d)
    (show a+i+1≤bayWidth d-bayHeight d by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (a+i+1)=
    2*jsnTop d (bayWidth d) (bayHeight d) (a+i)+b at bit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
  omega

#print axioms crn_line
#print axioms crn_top
#print axioms crn_shift
#print axioms crn_repr
#print axioms crn_child

end FiveSeedForest
