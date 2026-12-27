import KigeliaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kgl_width24 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤24)
    (test : kglClear (p%4096) 1 0 0=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  kgl_height (t:=23) D free pp fac near (by decide) (by decide) (by decide) (by decide) test

theorem kgl_width26 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤26)
    (test : kglClear (p%4096) 3 0 0=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  kgl_height (t:=25) D free pp fac near (by decide) (by decide) (by decide) (by decide) test

theorem kgl_width28 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤28)
    (test : kglClear (p%4096) 6 0 1=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  kgl_height (t:=27) D free pp fac near (by decide) (by decide) (by decide) (by decide) test

theorem kgl_width30 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤30)
    (test : kglClear (p%4096) 12 0 3=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  kgl_height (t:=29) D free pp fac near (by decide) (by decide) (by decide) (by decide) test

theorem kgl_width32 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤32)
    (test : kglClear (p%4096) 24 0 6=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  kgl_height (t:=31) D free pp fac near (by decide) (by decide) (by decide) (by decide) test

theorem kgl_width34 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤34)
    (test : kglClear (p%4096) 48 0 12=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  kgl_height (t:=33) D free pp fac near (by decide) (by decide) (by decide) (by decide) test

theorem kgl_width36 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤36)
    (test : kglClear (p%4096) 96 0 24=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  kgl_height (t:=35) D free pp fac near (by decide) (by decide) (by decide) (by decide) test

theorem kgl_width38 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤38)
    (test : kglClear (p%4096) 193 1 48=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  kgl_height (t:=37) D free pp fac near (by decide) (by decide) (by decide) (by decide) test

theorem kgl_width40 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤40)
    (test : kglClear (p%4096) 386 12 96=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  kgl_height (t:=39) D free pp fac near (by decide) (by decide) (by decide) (by decide) test

#print axioms kgl_width24
#print axioms kgl_width26
#print axioms kgl_width28
#print axioms kgl_width30
#print axioms kgl_width32
#print axioms kgl_width34
#print axioms kgl_width36
#print axioms kgl_width38
#print axioms kgl_width40

end FiveSeedForest
