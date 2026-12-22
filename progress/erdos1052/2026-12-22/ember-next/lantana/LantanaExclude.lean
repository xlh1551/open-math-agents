import LantanaNegative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_exclude (H : LantanaBand d j a D k q)
    (P : LantanaPower t m v b C) (shape : q=C+2^m*(2^v-1)^2)
    (phase : (k+v+2)%4=t%4)
    (ba : b≤a) (mp : 0<M) (scale : M*(2^a)^2=2^j*2^k)
    (eq : 2^j*q=M*D^2+(C+q*D))
    (cle : C≤2^a) (tiny : (2*q+1)*2^v<2^(a-b))
    (room : v+1+(v+1)≤j)
    (upper : m=0 → ∃ f x, C=2^(j-x) ∧ NettleUpper e d f x j h q) : False := by
  have bt := P.bt
  have total := P.total
  have cc := P.cc
  rcases lantana_positive H P shape phase with ⟨kt,mod,vp,vb⟩|⟨kt,mod,bv,mz⟩
  · have := lantana_high H.legal H.pos H.sum H.room vp vb ba (by omega : k+2=m+2*v)
      (by omega) (by rwa [kt]) shape mp scale eq H.high cle tiny
    have := P.odd
    omega
  obtain ⟨f,x,Cx,W⟩ := upper mz
  have dist := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (cc.symm.trans Cx).le
  rw [Cx,mz,pow_zero,one_mul] at shape
  have := lantana_upper W H.legal shape (by omega) room (by omega)
  omega

#print axioms lantana_exclude

end FiveSeedForest
