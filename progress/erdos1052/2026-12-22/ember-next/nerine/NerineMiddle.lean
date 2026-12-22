import NerineRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_middle (H : NettleUpper e d f x j h q)
    (band : LantanaBand d j (j-h) (2^j-d) k q) (ee : e%8=1)
    (split : j-x=k+1) (kp : 1≤k) (mod : (x+1)%4=2) : False := by
  have hit := nerine_read H band.legal ee (i:=k-1) (c:=2) (by omega) _ (nerine_cycle (x+1))
  dsimp only at hit
  rw [mod] at hit
  obtain ⟨lo,hi⟩ := lantana_bound band
  have eq : 2^k=2*2^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel kp]
  rw [pow_add,eq] at hi
  rw [eq] at lo
  have zp : 0<2^(k-1) := by positivity
  have nl : 2≤(q-1)/2^(k-1) := (Nat.le_div_iff_mul_le zp).mpr (by omega)
  have nh : (q-1)/2^(k-1)<8 := (Nat.div_lt_iff_lt_mul zp).mpr (by omega)
  have nq : (q-1)/2^(k-1)=3 := by omega
  obtain ⟨l,r⟩ := nerine_floor (q-1) zp
  rw [nq] at l r
  exact lantana_middle band (by rw [eq];omega) (by rw [eq];omega)

theorem nerine_last (H : NettleUpper e d f x j h q)
    (band : LantanaBand d j (j-h) (2^j-d) k q) (ee : e%8=1)
    (split : j-x=k) (kp : 1≤k) (mod : (x+1)%4=3) (oh : h%2=1) : False := by
  have top := nerine_read H band.legal ee (i:=k) (c:=0) (by omega) _ (nerine_cycle (x+1))
  have hit := nerine_read H band.legal ee (i:=k-1) (c:=1) (by omega) _ (nerine_cycle (x+1))
  dsimp only at top hit
  rw [mod] at top hit
  obtain ⟨lo,hi⟩ := lantana_bound band
  rw [pow_add] at hi
  have zp : 0<2^k := by positivity
  have nl : 1≤(q-1)/2^k := (Nat.le_div_iff_mul_le zp).mpr (by omega)
  have nh : (q-1)/2^k<4 := (Nat.div_lt_iff_lt_mul zp).mpr (by omega)
  have nq : (q-1)/2^k=2 := by omega
  have eq : 2^k=2^(k-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel kp]
  rw [eq,←Nat.div_div_eq_div_mul] at nq
  have nq' : (q-1)/2^(k-1)=5 := by omega
  obtain ⟨l,r⟩ := nerine_floor (q-1) (show 0<2^(k-1) by positivity)
  rw [nq'] at l r
  exact nerine_high band (Nat.sub_add_cancel H.hc).symm oh (by rw [eq];omega) (by rw [eq];omega)

#print axioms nerine_middle
#print axioms nerine_last

end FiveSeedForest
