import CamassiaFilters

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def cmsHit (t k p n : ℕ) : Bool :=
  (k == 24 && p == 2^24 && n / 2^(k+1-t) == 2^(t-3)) ||
  (t == 11 && k == 56 && p == 31*2^52 && n / 2^(k+1-t) == 961)

def cmsWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, p, n => cmsNode l w t k p n && !(cmsHit t k p n)
  | r+1, k, p, n =>
    (cmsNode l w t k p n && !(cmsHit t k p n)) && (cmsEnd l w t k n ||
      [0,1].any fun i => [0,1].any fun b => cmsWalk l w t r (k+1) (2*p+i) (2*n+b))

def cmsAll (w t : ℕ) : Bool :=
  (List.range 15).all fun b => (List.range 4).all fun i =>
    (List.range 4).all fun n => !(cmsWalk (4*b+1) w t 113 2 (4+i) n)

set_option maxHeartbeats 20000000

theorem cms_eleven : cmsAll 3 11=true := by decide +kernel
theorem cms_twelve : cmsAll 1 12=true := by decide +kernel

#print axioms cms_eleven
#print axioms cms_twelve

end FiveSeedForest
