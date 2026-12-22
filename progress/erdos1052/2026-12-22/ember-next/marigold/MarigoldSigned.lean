import MarigoldPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X Y α β c : ℤ}

def marigoldBound (A : ℕ) (c : ℤ) (b : ℕ) :=
  16*(A+1+(c.natAbs+1)*2^(b+1))

theorem marigold_offset (bad : PoppyBad e d) (ep : e.Prime) (odd : A%2=1)
    (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)])
    (large : 2^(16*marigoldBound A c b)≤Nat.log 2 e) :
    2*bayWidth d+Nat.log 2 e+b<e := by
  by_contra! short
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,q,k,H⟩ := ginger_data D free ep fail
  have cap := xenon_limit (a:=b) H.witness ep.pos (by omega)
  have le : k≤2^(b+1) := by rw [pow_succ];omega
  have term := Nat.mul_le_mul_left c.natAbs le
  have pos := Nat.le_mul_of_pos_left (2^(b+1)) (show 0<c.natAbs+1 by omega)
  have size := Int.natAbs_sub_le (3*(A:ℤ)) (c*k)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    show (3:ℤ).natAbs=3 by decide] at size
  apply marigold_record ⟨n,S,D,free,rfl,fail⟩ H odd res
    (R:=marigoldBound A c b) _ large
    <;> unfold marigoldBound <;> rw [add_mul,one_mul] <;> omega

theorem marigold_precision (ep : 0<e) (ap : 0<A) (small : c.natAbs+1≤Nat.log 2 e)
    (rep : (A:ℤ)*e=2^a+c) :
    (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)] := by
  have le := (Nat.pow_log_le_self 2 ep.ne').trans (Nat.le_mul_of_pos_left e ap)
  have step : Nat.log 2 e≤a := by
    by_contra! low
    let s := Nat.log 2 e
    have bd := Nat.pow_le_pow_right (by decide : 0<2) (show a≤s-1 by unfold s;omega)
    have hi := Nat.lt_two_pow_self (n:=s-1)
    have id : 2^s=2^(s-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by unfold s;omega)]
    rw [←Int.natCast_mul,show (2:ℤ)^a=((2^a:ℕ):ℤ) by norm_cast] at rep
    change 2^s≤A*e at le
    change c.natAbs+1≤s at small
    omega
  rw [rep]
  exact Int.add_modEq_right_iff.mpr (pow_dvd_pow _ step)

theorem marigold_eventual (A : ℕ) (c : ℤ) (b : ℕ) (odd : A%2=1) :
    ∃ s₀ : ℕ, ∀ e d a : ℕ, PoppyBad e d → e.Prime → (A:ℤ)*e=2^a+c →
      s₀≤Nat.log 2 e → 2*bayWidth d+Nat.log 2 e+b<e := by
  refine ⟨max (c.natAbs+1) (2^(16*marigoldBound A c b)),?_⟩
  intro e d a bad ep rep large
  have h := max_le_iff.mp large
  exact marigold_offset bad ep odd (marigold_precision ep.pos (by omega) h.1 rep) h.2

#print axioms marigold_offset
#print axioms marigold_precision
#print axioms marigold_eventual

end FiveSeedForest
