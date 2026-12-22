import JadePrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def KalmiaSide (e d j h u q C : ℕ) : Prop :=
  (C=1 ∧ PeonyLower e d j h u q) ∨
  (C=2^u ∧ ∃ f a, u=j-a ∧ NettleUpper e d f a j h q)

theorem kalmia_index (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1) :
    ∃ q C, KalmiaSide e F.value F.width (F.cost m) (elmDistance e (2*F.width)) q C := by
  rcases le_or_gt (2*F.width) e with lo|hi
  · obtain ⟨q,H⟩ := peony_lower F mm least dvd
      (show e=2*F.width+elmDistance e (2*F.width) by unfold elmDistance;omega)
    exact ⟨q,1,Or.inl ⟨rfl,H⟩⟩
  have proper : F.value<2^e+1 := by
    have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper hi
  have := H.split
  exact ⟨q,_,Or.inr ⟨rfl,f,a,by unfold elmDistance;omega,H⟩⟩

theorem kalmia_upper (H : NettleUpper e d f a j h q) (odd : Odd e) :
    d*(2^(e/2)*2^(((j-a)+3)/2)+q) = 2^e*2^(j-a)+2^(j-a)+d^2 := by
  have split := H.split
  have lt := H.lt
  have parity := Nat.odd_iff.mp odd
  have eq := H.first
  rw [←pow_add,show e/2+((j-a)+3)/2=j+1 by omega,pow_succ',←pow_add,
    show e+(j-a)=j*2 by omega,pow_mul]
  have sub := Nat.sub_add_cancel H.below.le
  generalize 2^j-d=D at eq sub
  rw [←sub]
  nlinarith only [eq]

theorem kalmia_partner (H : KalmiaSide e d j h u q C) (odd : Odd e)
    (dm : d ≡ 1 [MOD L]) :
    2^(e/2)*2^((u+3)/2)+q ≡ 1+2^u+2^e*C [MOD L] := by
  have id := dm.symm.mul_left (2^(e/2)*2^((u+3)/2)+q)
  rw [mul_one,mul_comm _ d] at id
  rcases H with ⟨rfl,H⟩|⟨rfl,f,a,rfl,H⟩
  · rw [jade_identity H odd] at id
    have r := ((dm.pow 2).mul_left (2^u)).add_left (1+2^e)
    rw [one_pow,mul_one] at r
    rw [mul_one,add_right_comm]
    exact id.trans r
  rw [kalmia_upper H odd] at id
  have r := (dm.pow 2).add_left (2^e*2^(j-a)+2^(j-a))
  rw [one_pow] at r
  rw [add_comm 1,add_comm (2^(j-a)+1),←add_assoc]
  exact id.trans r

#print axioms kalmia_index
#print axioms kalmia_upper
#print axioms kalmia_partner

end FiveSeedForest
