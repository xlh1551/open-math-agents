import FoxgloveShort

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S W : ℕ}

theorem fox_long (H : FoxShape u x y b S W B)
    (legal : Ivy V) (oy : y%2=1) (ws : W^2%15=1)
    (adj : Y+W=X ∨ X+W=Y) (div : b∣X)
    (hit : 4*V+(1+3*W^2) ≡ S [MOD 2*S]) (eq : Y+1=2^r*(2*z+1))
    (long : y≤r+1) : False := by
  have two := H.two
  have half : S=2*2^(y-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega),H.side]
  have dom := H.dom
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^(y-1)≤2^x by rw [←H.base];omega)
  have xd : 2^(y-1)∣X := (show 2^(y-1)∣b by rw [H.base];exact pow_dvd_pow _ le).trans div
  have yd : 2^(y-1)∣Y+1 := by rw [eq];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have cap := H.cap
  have wp := H.ow.pos
  have one : W=1 := by
    rcases adj with minus|plus
    · have dv := Nat.dvd_sub xd yd
      rw [←minus,show Y+W-(Y+1)=W-1 by omega] at dv
      by_contra! no
      have := Nat.le_of_dvd (by omega : 0<W-1) dv
      omega
    have dv := Nat.dvd_sub yd xd
    rw [←plus,show X+W+1-X=W+1 by omega] at dv
    have := Nat.le_of_dvd (by omega : 0<W+1) dv
    have three := bell_even (show (y-1)%2=0 by omega)
    have wd : 3∣W := by omega
    have := dvd_mul_of_dvd_left wd W
    rw [sq] at ws
    omega
  have md : 4*(V+1) ≡ 2^y [MOD 2*2^y] := by
    rw [one,H.side,show 4*V+(1+3*1^2)=4*(V+1) by ring] at hit
    exact hit
  have stop := fox_order legal two md
  omega

theorem fox_runs (H : FoxShape u x y b S W B)
    (iy : Ivy Y) (iv : Ivy V) (oy : y%2=1) (ws : W^2%15=1)
    (adj : Y+W=X ∨ X+W=Y) (div : b∣X)
    (hit : 4*V+(1+3*W^2) ≡ S [MOD 2*S]) : False := by
  have ev := (fox_sizes H).2.1.trans div
  have yo : Y%2=1 := by have := Nat.odd_iff.mp H.ow;omega
  obtain ⟨r,w,⟨z,rfl⟩,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show Y+1≠0 by omega)
  rcases le_or_gt y (r+1) with long|short
  · exact fox_long H iv oy ws adj div hit eq long
  exact fox_short H iv yo adj div hit eq (lantana_ones iy eq) short

#print axioms fox_long
#print axioms fox_runs

end FiveSeedForest
