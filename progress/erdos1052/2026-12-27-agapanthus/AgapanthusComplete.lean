import AgapanthusPrime
import AgapanthusTable
import AgapanthusLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open FiveNoFive FiveSuccessorCatalog

variable {n d j : ℕ} {S : Finset ℕ}

theorem agp_link :
    agpIndex<2^520 ∧ agpCenter agpH agpP agpIndex=agpE := by decide +kernel

theorem agp_all (D : Data n S) (free : CamelliaFree n S d)
    (top : padicValNat 2 n≤agpCenter agpH agpP j) :
    4*bayHeight d+8205≤agpCenter agpH agpP j := by
  obtain ⟨size,room,phase,big,_⟩ := agp_limits
  exact agp_height D free agp_table size room phase big top

theorem agp_intervals (D : Data n S) (free : CamelliaFree n S d)
    (idx : j<2^520) (left : agpCenter agpH agpP j≤padicValNat 2 n+1024)
    (right : padicValNat 2 n≤agpCenter agpH agpP j) :
    4*bayHeight d+7181≤padicValNat 2 n ∧
    4*bayHeight d+7*Nat.log 2 (padicValNat 2 n)+20≤padicValNat 2 n := by
  obtain ⟨_,_,_,_,base,_,size⟩ := agp_limits
  exact agp_seven (agp_all D free right) left right (agp_center base size idx)

theorem agp_prime_interval (D : Data n S) (free : CamelliaFree n S d)
    (left : agpE≤padicValNat 2 n+85)
    (right : padicValNat 2 n≤agpE) :
    4*bayHeight d+8*Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n := by
  have h : 4*bayHeight d+8205≤agpE := by
    rw [←agp_link.2] at right ⊢
    exact agp_all D free right
  exact agp_eight h left right agp_size.2.1

theorem agp_separation {i : ℕ} (lt : i<j) :
    agpCenter agpH agpP i+1024<agpCenter agpH agpP j := by
  obtain ⟨_,_,_,_,_,spacing,_⟩ := agp_limits
  exact agp_disjoint spacing lt

theorem agp_wide (D : Data n S) (free : CamelliaFree n S d)
    (idx : j<2^6693) (left : agpCenter agpH agpP j≤padicValNat 2 n+1024)
    (right : padicValNat 2 n≤agpCenter agpH agpP j) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨_,_,_,_,base,_,size⟩ := agp_limits
  have cap : agpCenter agpH agpP j<2^7197 := by
    calc
      _ = 4*agpH+13+16*agpP*j := agp_expand agpH agpP j
      _ < 16*agpP*(j+1) := by rw [mul_add,mul_one];omega
      _ ≤ 2^504*2^6693 := Nat.mul_le_mul size.le (by omega)
      _ = 2^7197 := by rw [←pow_add]
  have ht := agp_all D free right
  have upper := Nat.log_lt_of_lt_pow (show padicValNat 2 n≠0 by omega) (right.trans_lt cap)
  exact agp_original ht left (by omega)

#print axioms agp_link
#print axioms agp_all
#print axioms agp_intervals
#print axioms agp_prime_interval
#print axioms agp_separation
#print axioms agp_wide

end FiveSeedForest
