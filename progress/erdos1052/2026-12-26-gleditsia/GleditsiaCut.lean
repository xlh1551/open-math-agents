import GleditsiaDefs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glt_cut (H : EndiveRecord e d j h u g m t f x q)
    (tp : 31≤t) (deep : t-1+L≤m) (bot : n=jsnBottom q m (t-1+L)) :
    n/2^L=(q-1)/2^u := by
  have off := H.offset
  rw [bot,jsnBottom,Nat.div_div_eq_div_mul,←pow_add,show m-(t-1+L)+L=u by omega]

theorem glt_copy (H : EndiveRecord e d j h u g m t f x q)
    (tp : 31≤t) (deep : t-1+L≤m) (bot : n=jsnBottom q m (t-1+L)) :
    (d-1)/2^(u-L)=n%2^L+2^L*((d-1)/2^u) := by
  have off := H.offset
  have ux := H.ux
  have shift := nerine_shift H.main (show j-x=u-L+L by omega)
  have read : n=(q-1)/2^(u-L) := by rw [bot,jsnBottom,show m-(t-1+L)=u-L by omega]
  rw [←read] at shift
  have scaled : 2^L*((d-1)/2^u+f)=2^L*(2^(x+1)+(q-1)/2^u) :=
    congrArg (fun z : ℕ => 2^L*z) (cms_shift H)
  rw [mul_add,mul_add (2^L) (2^(x+1)),←glt_cut H tp deep bot] at scaled
  have eq := Nat.mod_add_div n (2^L)
  omega

theorem glt_prefix (H : EndiveRecord e d j h u g m t f x q)
    (tp : 31≤t) (deep : t-1+L≤m) (bot : n=jsnBottom q m (t-1+L)) (le : i≤L) :
    (d-1)/2^(u-i)=2^i*((d-1)/2^u)+n%2^L/2^(L-i) := by
  have off := H.offset
  have div : (d-1)/2^(u-L)/2^(L-i)=(n%2^L+2^L*((d-1)/2^u))/2^(L-i) :=
    congrArg (fun z : ℕ => z/2^(L-i)) (glt_copy H tp deep bot)
  have pow : 2^L*((d-1)/2^u)=2^(L-i)*(2^i*((d-1)/2^u)) := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel le]
  rw [Nat.div_div_eq_div_mul,←pow_add,show u-L+(L-i)=u-i by omega,pow,
    Nat.add_mul_div_left _ _ (by positivity),add_comm] at div
  exact div

theorem glt_forward (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 31≤t) (deep : t-1+L≤m) (bot : n=jsnBottom q m (t-1+L))
    (pp : p.Prime) (oddp : p≠2) (small : p≤17) (le : i≤L) :
    (2^i*(((d-1)/2^u)%p)+n%2^L/2^(L-i)+1)%p ≠ 0 := by
  have md := (((Nat.mod_modEq ((d-1)/2^u) p).mul_left (2^i)).add_right
    (n%2^L/2^(L-i))).add_right 1
  rw [←glt_prefix H tp deep bot le] at md
  have large := H.large
  unfold Nat.ModEq at md
  intro hit
  exact saffron_avoid bad pp oddp (ulmus_small bad (by omega)) (u-i)
    (Nat.dvd_of_mod_eq_zero (md.symm.trans hit))

#print axioms glt_cut
#print axioms glt_copy
#print axioms glt_prefix
#print axioms glt_forward

end FiveSeedForest
