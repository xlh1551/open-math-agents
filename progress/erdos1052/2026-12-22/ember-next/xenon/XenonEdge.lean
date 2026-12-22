import XenonShort

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xenon_edge (W : XenonWitness e d j h u q 6) (eq : e%16=3) :
    e%128=83 ∧ q%256=17 ∧ d%256=241 := by
  have far := W.far
  have q8 := xenon_quotient W (w:=8) (by omega)
  change (q+e*6)%256=3%256 at q8
  have q5 : q%32=17 := by omega
  have inv := iris_inverse W.lower
  have five := inv.of_dvd (pow_dvd_pow 2 (by omega : 5≤u))
  change q*d%32=1%32 at five
  rw [Nat.mul_mod,q5] at five
  have d5 : d%32=17 := by omega
  have row : ∀ z∈ivyBase 8,z%32=16 → z=240 := by decide +kernel
  have mem := ivy_base (wattle_ivy W.path) 8
  change (d-1)%256∈ivyBase 8 at mem
  have key := row _ mem (by omega)
  have d8 : d%256=241 := by omega
  have eight := inv.of_dvd (pow_dvd_pow 2 (by omega : 8≤u))
  change q*d%256=1%256 at eight
  rw [Nat.mul_mod,d8] at eight
  have qinv : 17*(q%256*241)%256=17%256 := by
    rw [Nat.mul_mod 17, eight]
  rw [←mul_assoc,mul_comm 17,mul_assoc] at qinv
  omega

#print axioms xenon_edge

end FiveSeedForest
