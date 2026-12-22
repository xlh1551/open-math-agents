import LupineJump

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lup_lower (bad : PoppyBad e d) (lower : 2*bayWidth d≤e)
    (pp : p.Prime) (fac : e=p*r) (limit : r≤4*p) (kp : 1≤k)
    (shift : r+2*k=A*(p-1)+1) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    let b := knaIndex A p
    Nat.log 2 e+1+b≤max (2*u) (u+g)+4*k := by
  obtain ⟨m,q,H⟩ := sweetpea_data bad lower
  obtain ⟨t,time⟩ := H.odd
  obtain ⟨c,R,K,cl⟩ := lup_table bad pp fac limit shift
  have le := lup_jump bad H K kp (lup_big bad fac limit) cl time
  dsimp only
  omega

open FiveNoFive FiveSuccessorCatalog

theorem lup_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (limit : r≤4*p)
    (kp : 1≤k) (ks : k≤3) (shift : r+2*k=A*(p-1)+1)
    (window : let e := padicValNat 2 n
              let j := bayWidth d
              let b := knaIndex A p
              let u := e-2*j
              (2*j≤e → 2*u+4*k≤Nat.log 2 e+b ∧ u+4*k≤12+b) ∧
              (e<2*j → 2*j-e<17+b ∨ e<2^(33+b))) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  rcases le_or_gt (2*bayWidth d) (padicValNat 2 n) with lo|hi
  · by_contra! fail
    have bad : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,fail⟩
    have big := (quill_facts bad).2.2.1
    have lg : 16≤Nat.log 2 (padicValNat 2 n) := Nat.le_log_of_pow_le (by decide) big
    have le := lup_lower bad lo pp fac limit kp shift
    obtain ⟨left,right⟩ := window.1 lo
    omega
  exact kna_height D free hi pp fac limit kp ks shift (window.2 hi)

theorem lup_twice {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (ratio : r+5=2*p)
    (lower : padicValNat 2 n≤2*bayWidth d+4)
    (upper : 2*bayWidth d≤padicValNat 2 n+16 ∨ padicValNat 2 n<2^33) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  have bad : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,fail⟩
  have big := (quill_facts bad).2.2.1
  have lg : 16≤Nat.log 2 (padicValNat 2 n) := Nat.le_log_of_pow_le (by decide) big
  have limit : r≤4*p := by omega
  have shift : r+2*2=2*(p-1)+1 := by omega
  have ge := Nat.pow_le_pow_right (by decide : 0<2)
    (show 33≤33+knaIndex 2 p by omega)
  exact fail.not_ge (lup_height D free pp fac limit (by decide : 1≤2)
    (by decide) shift (by dsimp only;omega))

#print axioms lup_lower
#print axioms lup_height
#print axioms lup_twice

end FiveSeedForest
