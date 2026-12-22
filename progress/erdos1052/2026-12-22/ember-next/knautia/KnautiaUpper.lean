import KnautiaSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kna_upper (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (pp : p.Prime) (fac : e=p*r) (limit : r≤4*p) (kp : 1≤k)
    (shift : r+2*k=A*(p-1)+1) :
    let u := 2*bayWidth d-e
    let g := e+4-4*bayHeight d
    let s := Nat.log 2 e
    let b := knaIndex A p
    (2*k<u+1 ∧ s+5+b≤u+g ∧ 17+b≤u ∧ 33+b≤s) ∨
    (u+1≤2*k ∧ s+1+b+u≤g+4*k ∧ 13+b+u≤4*k) := by
  intro u g s b
  obtain ⟨c,R,K⟩ := kna_table bad pp fac limit shift
  obtain ⟨f,x,m,q,H,_⟩ := eust_data bad upper (R:=(2:ℤ)^(e/2)) (Int.ModEq.refl _)
  have width : 4*bayHeight d+2*bayWidth d≤2*e := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    exact (endive_width D free fail upper).1
  have fail := (quill_facts bad).2.2.2.2.1
  have ht := H.time
  rcases kna_alternative bad upper H K kp with small|large
  · left
    unfold u g s b
    omega
  right
  unfold u g s b
  omega

theorem kna_three (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (pp : p.Prime) (fac : e=p*r) (limit : r≤4*p) (kp : 1≤k) (ks : k≤3)
    (shift : r+2*k=A*(p-1)+1) :
    let b := knaIndex A p
    17+b≤2*bayWidth d-e ∧ 2^(33+b)≤e := by
  intro b
  rcases kna_upper bad upper pp fac limit kp shift with small|large
  · exact ⟨small.2.2.1,(Nat.pow_le_pow_right (by decide : 0<2) small.2.2.2).trans
      (Nat.pow_log_le_self 2 (by have := (quill_facts bad).2.2.1;omega))⟩
  omega

open FiveNoFive FiveSuccessorCatalog

theorem kna_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (limit : r≤4*p)
    (kp : 1≤k) (ks : k≤3) (shift : r+2*k=A*(p-1)+1)
    (small : 2*bayWidth d-padicValNat 2 n<17+knaIndex A p ∨
      padicValNat 2 n<2^(33+knaIndex A p)) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  have bad : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,fail⟩
  obtain ⟨a,b⟩ := kna_three bad upper pp fac limit kp ks shift
  omega

#print axioms kna_upper
#print axioms kna_three
#print axioms kna_height

end FiveSeedForest
