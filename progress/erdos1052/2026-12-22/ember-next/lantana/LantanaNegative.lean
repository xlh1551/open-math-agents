import LantanaMinus

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def LantanaPhase (k t v C : ℕ) : Prop :=
  (v%4=3 ∧ C=1 ∧ k%4=t%4) ∨
  (v%4=1 ∧ k%4=(t+2)%4) ∨
  (v%4=0 ∧ k%4=(t+1)%4)

theorem lantana_negative (H : LantanaBand d j a D k q)
    (P : LantanaPower t m v b C) (shape : q=C+2^m*(2^v+1)^2)
    (va : v≤a) (phase : LantanaPhase k t v C) : False := by
  obtain ⟨lo,hi⟩ := lantana_bound H
  obtain ⟨lb,ub,one,two,zero⟩ := lantana_minus P shape
  have kt : k<t+3 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add];omega
  have tk := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lb.trans_le hi)
  rcases phase with ⟨mod,rfl,pr⟩|⟨mod,pr⟩|⟨mod,pr⟩
  · have := P.total
    have := lantana_shift H shape (by omega) (by omega) va
    omega
  · have h := one (by omega)
    rw [show k=t+2 by omega,pow_add] at lo
    omega
  have eq : k=t+1 := by omega
  have v0 : v=0 := by
    by_contra no
    have h := two (by omega)
    rw [eq,pow_succ'] at lo
    omega
  obtain ⟨left,right⟩ := zero v0
  exact lantana_middle H (by rw [eq,pow_succ'];omega) (by rw [eq,pow_succ'];omega)

#print axioms lantana_negative

end FiveSeedForest
