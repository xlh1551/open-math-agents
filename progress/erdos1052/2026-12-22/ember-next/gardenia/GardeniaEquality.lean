import GardeniaEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem gardenia_equality (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (eq : padicValNat 2 n+1=4*bayHeight d) :
    let e := padicValNat 2 n
    let h := bayHeight d
    2*bayWidth d<e ∧ h%12=5 ∧ (2*2^h-3).Prime ∧ (4*2^h-7).Prime ∧ 65536≤e := by
  intro e h
  have low : 32768≤e := ((gardenia_candidate D free).resolve_left (Nat.not_le.mpr bad)).1
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ht : e+1=4*h := eq
  have large : 8193≤h := by omega
  obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  have proper : F.value<2^e+1 := by
    have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  have single := (camellia_odd F mm least odd dvd proper (by rw [←cost];exact bad)).1
  have heq : e+1=4*F.cost m := by rw [←cost];exact ht
  have high : 7≤F.cost m := by omega
  have side := gardenia_side F mm least odd dvd single high heq
  obtain ⟨m1,m2,mod4⟩ := gardenia_low_edge F mm least prime odd dvd single side.le heq
  have ph : h%12=5 := by have := mod4 high;unfold h;omega
  rw [←cost] at m1 m2
  refine ⟨by rw [w];exact side,ph,m1,m2,?_⟩
  by_contra! small
  obtain ⟨m0,hp,_⟩ := camellia_leaf D free
  have five : ¬5∣4*h-1 := by rw [←ht,Nat.add_sub_cancel];exact no_five_index D
  exact gardenia_sieve large (by omega) ph five hp m0 m1 m2

#print axioms gardenia_equality

end FiveSeedForest
