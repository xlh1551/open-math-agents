import UrospermumShiftDensity
import UrospermumShiftLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_shift_standard_rate (large : 9*(b+32)≤2*R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ 2^b*E.card≤2^(R-1) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        UroShiftRange (23*R/5) R (14*R/5) (R/2) (3*R) ((7*R+9)/10) (2*R/5) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := uro_shift_uniform R (by omega)
  refine ⟨E,sub,(Nat.mul_le_mul_left _ card).trans ?_,ok⟩
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem uro_shift_wide_rate (large : 45*(b+32)≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ 2^b*E.card≤2^(R-1) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        UroShiftRange (141*R/25) (7*R/5) (88*R/25) (7*R/10) (93*R/25) ((9*R+9)/10) (3*R/5) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := uro_shift_uniform_wide R (by omega)
  refine ⟨E,sub,(Nat.mul_le_mul_left _ card).trans ?_,ok⟩
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem uro_shift_range_256 (pp : p.Prime) (fac : e=p*r) (shift : r=m*(p-1)+t)
    (tt : 7≤t) (mb : m<2^(b+1)) (tb : t<2^(b+1))
    (ub : elmDistance e (2*j)+5*b≤209)
    (dt : 2*t+5*b≤1378) (branch : 2*j≤e ∨ 2*(t+elmDistance e (2*j))+5*b≤1378) :
    UroShiftRange 1177 256 716 128 768 180 102 e j := by
  by_cases small : Nat.log 2 e≤1177
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨small,by omega⟩)))))
  have lim := uro_shift_small pp fac shift tt mb tb
  right
  exact uro_shift_log (K:=101-2*b) pp fac shift tt mb tb (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem uro_shift_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r m t b : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r → r=m*(p-1)+t → 7≤t → m<2^(b+1) → t<2^(b+1) →
        elmDistance (padicValNat 2 n) (2*bayWidth d)+5*b≤209 →
        2*t+5*b≤1378 →
        (2*bayWidth d≤padicValNat 2 n ∨ 2*(t+elmDistance (padicValNat 2 n) (2*bayWidth d))+5*b≤1378) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := uro_shift_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r m t b D free pp fac shift tt mb tb ub dt branch clear
  exact h n S d D free (uro_shift_range_256 pp fac shift tt mb tb ub dt branch) clear

theorem uro_shift_examples :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r m t : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r → r=m*(p-1)+t → 7≤t →
        ((m≤31 ∧ t≤31 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤189) ∨
         (m≤511 ∧ t≤500 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤169) ∨
         (m<2^33 ∧ t≤560 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤49)) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := uro_shift_at_256
  refine ⟨E,sub,card,?_⟩
  intro n S d p r m t D free pp fac shift tt win clear
  rcases win with ⟨hm,ht,hu⟩|⟨hm,ht,hu⟩|⟨hm,ht,hu⟩
  · exact h n S d p r m t 4 D free pp fac shift tt (by omega) (by omega) (by omega)
      (by omega) (Or.inr (by omega)) clear
  · exact h n S d p r m t 8 D free pp fac shift tt (by omega) (by omega) (by omega)
      (by omega) (Or.inr (by omega)) clear
  exact h n S d p r m t 32 D free pp fac shift tt hm (by omega) (by omega)
    (by omega) (Or.inr (by omega)) clear

#print axioms uro_shift_standard_rate
#print axioms uro_shift_wide_rate
#print axioms uro_shift_range_256
#print axioms uro_shift_at_256
#print axioms uro_shift_examples

end FiveSeedForest
