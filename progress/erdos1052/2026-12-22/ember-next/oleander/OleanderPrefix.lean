import OleanderValue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oleander_forbidden (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (dm : d∈F.nodes) (same : d ≡ x [MOD 8*2^w]) (ox : x%2=1)
    (low : 2*2^w≤x) (high : x<3*2^w) : False := by
  let j := d/(8*2^w)
  have r : d%(8*2^w)=x := Eq.trans same (Nat.mod_eq_of_lt (by omega : x<8*2^w))
  have dec : d=8*2^w*j+x := by
    rw [←r,add_comm]
    exact (Nat.mod_add_div _ _).symm
  have fst : d=2^(w+3)*j+x := by rw [pow_add,mul_comm (2^w)];exact dec
  have one := nettle_prefix F path dm fst (by omega) (by rw [pow_add];omega)
  have snd : d=2^(w+1)*(4*j+1)+(x-2*2^w) := by
    rw [pow_succ,show 2^w*2*(4*j+1)=8*2^w*j+2*2^w by ring]
    omega
  have two := nettle_prefix F path dm snd (by omega) (by rw [pow_succ];omega)
  omega

theorem oleander_linear (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (dm : d∈F.nodes) (H : NettleUpper e d f a c h q) (ep : e.Prime)
    (odd : Odd e) (bd : 2^(c-a)<2*q) : e≤8*q := by
  by_contra! far
  have ne : ¬3∣d := by have := F.residue d dm;omega
  obtain ⟨val,ou⟩ := oleander_value H ep odd ne bd far
  have nine := oleander_nine H val ou
  have room := oleander_room nine bd far H.split H.lt
  obtain ⟨w,x,cap,ox,rel,lo,hi⟩ := oleander_digit nine val ou
  have eq : 8*2^w=2^(w+3) := by rw [pow_add,mul_comm];rfl
  rw [eq] at rel
  have same := nettle_unique H.small H.odd H.oq ox
    (H.main.of_dvd (pow_dvd_pow 2 (by omega : w+3≤c))) rel
  rw [←eq] at same
  exact oleander_forbidden F path dm same ox lo hi

#print axioms oleander_forbidden
#print axioms oleander_linear

end FiveSeedForest
