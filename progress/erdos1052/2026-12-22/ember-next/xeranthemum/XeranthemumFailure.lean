import XeranthemumCast

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def xerSpan (e d p : ℕ) := (elmDistance e (2*bayWidth d)+Nat.log 2 e)/2+2*p+7

def XerRoom (e d p : ℕ) : Prop :=
  5*(elmDistance e (2*bayWidth d)+Nat.log 2 e)+4*p+12≤bayWidth d-bayHeight d

def XerLimits (L H a v : ℕ) : Prop := v<a+2*H ∧ 2*v<L-a+H

theorem xer_mono (lim : XerLimits L H a v) (le : H≤M) : XerLimits L M a v := by
  unfold XerLimits at *
  omega

theorem xer_failure {W T : ℤ} (bad : PoppyBad e d) (room : XerRoom e d p)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (tiny : |T|≤2^(a+p))
    (stop : a+v≤bayWidth d-bayHeight d)
    (dvd : (2:ℤ)^(a+v) ∣ W*((2^bayWidth d-d:ℕ):ℤ)-T) :
    XerLimits (bayWidth d-bayHeight d) (xerSpan e d p) a v := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨q,C,m,side,_,_,ou,scale,sm⟩ := dill_data D free fail
  obtain ⟨l,width,base⟩ := xer_cast side rfl (by omega) fail sm scale
  exact xer_signed base pos odd bound tiny stop dvd width room

#print axioms xer_mono
#print axioms xer_failure

end FiveSeedForest
