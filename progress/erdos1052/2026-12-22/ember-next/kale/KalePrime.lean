import KaleRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {c : ℤ} {S : Finset ℕ}

def kaleK (e u : ℕ) :=
  let v := 2^((u+3)/2)
  let a := if e%8=1 ∨ e%8=7 then 3+2^u-v else 3+2^u+v
  (a-gingerQ e u)/e

theorem kale_recover (H : GingerRecord e d j h u g m q k) (pos : 0<e)
    (bound : u+g≤2*Nat.log 2 e+12) : kaleK e u=k := by
  unfold kaleK
  dsimp only
  rw [ginger_recover H pos bound]
  have eq : (if e%8=1 ∨ e%8=7 then 3+2^u-2^((u+3)/2)
      else 3+2^u+2^((u+3)/2))=q+e*k := by
    rcases H.witness.eq with ⟨plus,step⟩|⟨minus,step⟩
    · rw [if_pos plus];omega
    rw [if_neg (by omega)];omega
  rw [eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pos]

theorem kale_prime (bad : PoppyBad e d) (ep : e.Prime) (odd : A%2=1)
    (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)]) :
    let s := Nat.log 2 e
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    u+g≤2*s+12 →
    3*(A:ℤ)-c*kaleK e u∣(A:ℤ) →
    4*s<3*u+8*Nat.log 2 A+21 := by
  dsimp only
  intro bound dv
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep fail
  rw [kale_recover H ep.pos bound] at dv
  exact kale_divisor H odd res dv

theorem kale_height (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (odd : A%2=1) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    let u := e-2*bayWidth d
    (A:ℤ)*e ≡ c [ZMOD 2^s] →
    3*(A:ℤ)-c*kaleK e u∣(A:ℤ) →
    u≤s+24 → 3*u+8*Nat.log 2 A+21≤4*s →
    4*bayHeight d+s≤e+15 := by
  intro e s u res dv cap room
  by_contra! fail
  have bad : PoppyBad e d := ⟨n,S,D,free,rfl,fail⟩
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep fail
  have gap : e+4-4*bayHeight d+12≤s := H.cap
  exact room.not_gt (kale_prime bad ep odd res (by change u+(e+4-4*bayHeight d)≤2*s+12;omega) dv)

#print axioms kale_recover
#print axioms kale_prime
#print axioms kale_height

end FiveSeedForest
