import ImpatiensTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem imp_uniform (bad : PoppyBad e d) (pp : p.Prime)
    (fac : e=p*r) (limit : r≤4*p) (kp : 1≤k) (shift : r=A*(p-1)+2*k+1) :
    let j := bayWidth d
    let s := Nat.log 2 e
    let u := e-2*j
    let g := e+4-4*bayHeight d
    (2*j≤e → s+4≤max (max (2*u) (4*k+2)) (u+g)) ∧
    (e<2*j → s+10≤2*g+4*k) := by
  obtain ⟨lo,hi⟩ := imp_table bad pp fac limit kp shift
  have levels : 3≤(impLevels A p).1 ∧ 1≤(impLevels A p).2 := by
    unfold impLevels
    split_ifs <;> decide
  intro j s u g
  dsimp only [j,s,u,g] at *
  constructor
  · intro h
    have := lo h
    omega
  intro h
  have := hi h
  omega

open FiveNoFive FiveSuccessorCatalog

theorem imp_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r)
    (limit : r≤4*p) (kp : 1≤k) (shift : r=A*(p-1)+2*k+1)
    (room : let e := padicValNat 2 n
            let j := bayWidth d
            let s := Nat.log 2 e
            let u := e-2*j
            let g := e+4-4*bayHeight d
            (2*j≤e → max (max (2*u) (4*k+2)) (u+g)<s+4) ∧
            (e<2*j → 2*g+4*k<s+10)) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  have bad : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,fail⟩
  obtain ⟨lo,hi⟩ := imp_uniform bad pp fac limit kp shift
  rcases le_or_gt (2*bayWidth d) (padicValNat 2 n) with h|h
  · exact (room.1 h).not_ge (lo h)
  exact (room.2 h).not_ge (hi h)

theorem imp_twice {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*(2*p+5))
    (side : 2*bayWidth d≤padicValNat 2 n)
    (width : padicValNat 2 n≤2*bayWidth d+15)
    (size : 2*(padicValNat 2 n-2*bayWidth d)≤Nat.log 2 (padicValNat 2 n)+3) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  have bad : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,fail⟩
  have big := (quill_facts bad).2.2.1
  have log : 16≤Nat.log 2 (padicValNat 2 n) := Nat.le_log_of_pow_le (by decide) big
  have high : 3≤p := by
    by_contra! no
    have : p*(2*p+5)≤2*(2*2+5) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have bound := (imp_uniform (A:=2) (k:=3) bad pp fac (by omega) (by decide) (by omega)).1 side
  omega

#print axioms imp_uniform
#print axioms imp_height
#print axioms imp_twice

end FiveSeedForest
