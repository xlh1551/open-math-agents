import OreganoNumeric

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_q (H : KalmiaSide e d j h u q C) (gap : u+(e+4-4*h)+8≤2*w) :
    0<q ∧ q≤2^w := by
  have cap := (kalmia_limit H).2.2
  constructor
  · rcases H with ⟨_,L⟩|⟨_,f,a,_,W⟩
    · have := L.first
      by_contra! no
      rw [show q=0 by omega,mul_zero] at this
      omega
    have := W.oq
    omega
  have up : q^2*2^(4*h)≤(2^w)^2*2^(4*h) := by
    rw [←pow_mul,←pow_add]
    exact cap.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    (Nat.le_of_mul_le_mul_right up (by positivity))

theorem oregano_divisor (H : KalmiaSide e d j h u q C) (odd : Odd e)
    (ou : u%2=1) (index : e=p*v) (len : p=2*n+1)
    (dp : d.Prime) (big : 2^v+1<d)
    (gap : u+(e+4-4*h)+8≤2*w)
    (nh : (16*p^4)^2≤64*(2^w)^2) (low : 23≤p) :
    2^v≤(64*(2^w)^2)^(9*((n+1)/2+1)) := by
  have oe := Nat.odd_iff.mp odd
  have vp : 0<v := by
    by_contra! no
    rw [show v=0 by omega,mul_zero] at index
    omega
  obtain ⟨qp,qm⟩ := oregano_q H gap
  obtain ⟨x,_,eq,ox,P,choice,link⟩ := poppy_root H (show 2*((e+u)/2)=e+u by omega)
  have sum : 2*((x+q)/2)=x+q := by omega
  obtain ⟨sq,shift,prod⟩ := sedge_powers_shift index odd ou len
  have dv := sedge_divisor index ⟨n,len⟩ (reed_square eq link sum).2 prod
    (reed_coprime choice dp big vp) sum shift
  rw [shift,←mul_assoc (4*q)] at eq
  refine oregano_numeric (x:=(x:ℤ)) (R:=2^((v+u)/2)) (B:=2^u) (q:=q)
    (b:=n%2) (W:=2^w) (n:=n) (by omega : 2≤p) (by omega) (by positivity)
    (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)) qp qm sq ?_ dv le_rfl nh (by omega) (by omega) (by omega)
  exact_mod_cast eq

#print axioms oregano_q
#print axioms oregano_divisor

end FiveSeedForest
