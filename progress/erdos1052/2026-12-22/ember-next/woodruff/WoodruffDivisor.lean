import WoodruffScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem woodruff_divisor (H : KalmiaSide e d j h u q C) (odd : Odd e)
    (ou : u%2=1) (index : e=p*v) (len : p=2*n+1)
    (mp : 0<M) (cap : M≤2^l) (side : WoodruffSide e d p M)
    (uw : u≤w) (gap : e+4-4*h+8≤w)
    (nh : 16*p^4≤1024*(2^(w+2*l))^4) (low : 3≤p) :
    2^v≤(1024*(2^(w+2*l))^4)^(9*((n+1)/2+1)) := by
  have oe := Nat.odd_iff.mp odd
  have vp : 0<v := by
    by_contra! no
    rw [show v=0 by omega,mul_zero] at index
    omega
  obtain ⟨qp,qm⟩ := tansy_q H uw gap
  obtain ⟨x,_,eq,ox,P,choice,link⟩ := poppy_root H (show 2*((e+u)/2)=e+u by omega)
  have sum : 2*((x+q)/2)=x+q := by omega
  obtain ⟨sq,shift,prod⟩ := sedge_powers_shift index odd ou len
  have pair := woodruff_partner index (by omega) vp side (kalmia_limit H).1 choice
    (reed_square eq link sum).2 prod
  obtain ⟨z,zz,dv⟩ := woodruff_sign pair link sum shift
  rw [shift,←mul_assoc (4*q)] at eq
  obtain ⟨sq',eq'⟩ := woodruff_scale (M:=M) sq eq
  obtain ⟨bw,qw⟩ := woodruff_size cap (Nat.pow_le_pow_right (by decide : 0<2) uw) qm
  refine sedge_numeric (x:=z) (R:=M*2^((v+u)/2)) (B:=M^2*2^u) (q:=M*q)
    (b:=n%2) (M:=2^(w+2*l)) (n:=n) (by omega : 2≤p) (by omega) (by positivity)
    bw (by positivity) qw sq' ?_ dv le_rfl nh (by omega) (by omega)
  rw [zz]
  exact_mod_cast eq'

#print axioms woodruff_divisor

end FiveSeedForest
