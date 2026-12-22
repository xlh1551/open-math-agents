import XanthiumAbove

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

open FiveNoFive FiveSuccessorCatalog

theorem xanthium_multiple (B b : ℕ) :
    ∃ D C : ℕ, ∀ (e d a A : ℕ), PoppyBad e d → e.Prime → e≤2*bayWidth d+Nat.log 2 e+b →
      1≤A → A*2^a≤e+B → e≤A*2^a+B → a≤D*Nat.log 2 A+C := by
  obtain ⟨D,C,below⟩ := xanthium_below B b
  refine ⟨D,C+2^((5*(b+B)+455)/18+1),?_⟩
  intro e d a A bad ep narrow ap left right
  by_cases low : e≤A*2^a
  · have high : e<2^(Nat.log 2 A+a+1) := by
      rw [show Nat.log 2 A+a+1=Nat.log 2 A+1+a by omega,pow_add 2 (Nat.log 2 A+1)]
      exact low.trans_lt (Nat.mul_lt_mul_of_pos_right
        (Nat.lt_pow_succ_log_self (by decide : 1<2) A) (by positivity))
    have le := Nat.log_lt_of_lt_pow ep.ne_zero high
    have cmp := Nat.mul_le_mul_left D (show Nat.log 2 e≤Nat.log 2 A+a by omega)
    rw [mul_add] at cmp
    have dv : 2^a∣e+(A*2^a-e) := by rw [Nat.add_sub_of_le low];exact dvd_mul_left _ _
    have aux := below e d a _ bad ep narrow (by omega) dv
    rw [Nat.succ_mul] at aux
    have bound : a≤D*Nat.log 2 A+C := by omega
    exact bound.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  have pos : 0<A*2^a := Nat.mul_pos ap (by positivity)
  have dv : 2^a∣e-(e-A*2^a) := by rw [Nat.sub_sub_self (by omega)];exact dvd_mul_left _ _
  have aux := xanthium_above (B:=B) bad ep narrow (by omega) (by omega) dv
  omega

theorem xanthium_height (B b : ℕ) :
    ∃ D C : ℕ, ∀ (n d a A : ℕ) (S : Finset ℕ), FiveNoFive.Data n S → CamelliaFree n S d →
      (padicValNat 2 n).Prime → 1≤A → A*2^a≤padicValNat 2 n+B →
      padicValNat 2 n≤A*2^a+B → D*Nat.log 2 A+C<a →
      padicValNat 2 n≤2*bayWidth d+Nat.log 2 (padicValNat 2 n)+b →
      4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨D,C,lim⟩ := xanthium_multiple B b
  refine ⟨D,C,?_⟩
  intro n d a A S data free ep ap left right grow width
  by_contra! fail
  exact grow.not_ge (lim _ d a A ⟨n,S,data,free,rfl,fail⟩ ep width ap left right)

#print axioms xanthium_multiple
#print axioms xanthium_height

end FiveSeedForest
