import MagnoliaLocal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable [Fact p.Prime]

theorem magnolia_nonzero (large : 2<p) (odd : Odd m) (root : (2:ZMod p)^m=1)
    (a b : ℕ) : (4:ZMod p)*((2^a)^2+2^b)≠0 := by
  have nz := magnolia_two large
  have four : (4:ZMod p)≠0 := by
    rw [show (4:ZMod p)=2*2 by norm_num]
    exact mul_ne_zero nz nz
  apply mul_ne_zero four
  intro h
  have bad := congrArg (fun t : ZMod p => t^m) (eq_neg_of_add_eq_zero_left h)
  change (((2:ZMod p)^a)^2)^m=(-(2:ZMod p)^b)^m at bad
  rw [odd.neg_pow,←pow_mul,←pow_mul,←pow_mul,←mul_assoc a 2 m,mul_comm (a*2) m,mul_comm b m,
    pow_mul,pow_mul (2:ZMod p) m b,root,one_pow,one_pow] at bad
  exact nz (by linear_combination bad)

theorem magnolia_reduce (root : (2:ZMod p)^m=1) (c : ℕ) :
    (2:ZMod p)^c=2^(c%m) := by
  calc
    _ = (2:ZMod p)^(c%m+m*(c/m)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,root,one_pow,mul_one]

theorem magnolia_translate (root : (2:ZMod p)^m=1) (ca : c%m=a) (ub : u%m=b)
    (eq : z^2+4*2^u=4*2^c*q+q^2) :
    ((q:ZMod p)+2*2^a-z)*(q+2*2^a+(z:ZMod p))=4*((2^a)^2+2^b) := by
  have key : (z:ZMod p)^2+4*2^u=4*2^c*q+(q:ZMod p)^2 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t:ZMod p)) eq
  rw [magnolia_reduce root c,magnolia_reduce root u,ca,ub] at key
  linear_combination -key

def magnoliaRes (S : Finset ℕ) (p : ℕ) := S.image (fun q : ℕ => (q:ZMod p))

theorem magnolia_one (large : 2<p) (odd : Odd m) (root : (2:ZMod p)^m=1)
    (S : Finset ℕ) (good : ∀q∈S,∃c u z : ℕ,c%m=a ∧ u%m=b ∧ z^2+4*2^u=4*2^c*q+q^2) :
    3*(magnoliaRes S p).card≤2*p := by
  have cap : 2*(magnoliaRes S p).card≤p+1 := by
    apply magnolia_local large (4*((2^a)^2+2^b)) (2*2^a) (magnolia_nonzero large odd root a b)
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨c,u,z,ca,ub,eq⟩ := good q hq
    exact ⟨z,magnolia_translate root ca ub eq⟩
  omega

#print axioms magnolia_nonzero
#print axioms magnolia_reduce
#print axioms magnolia_translate
#print axioms magnolia_one

end FiveSeedForest
