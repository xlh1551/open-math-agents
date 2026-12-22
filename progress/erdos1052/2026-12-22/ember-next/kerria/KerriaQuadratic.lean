import KerriaFamily

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def kerriaM (y : ℕ) := 16*primorial y
def kerriaE (x : ℕ) := x^2+x+1

def KerriaGood (y e : ℕ) : Prop :=
  1<e ∧ (∀ p : ℕ, p.Prime → p∣e → y<p ∧ p%6=1) ∧
    ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
      padicValNat 2 n=e → 4*bayHeight d+Nat.log 2 e≤e+15

theorem kerria_mp (y : ℕ) : 0<kerriaM y := Nat.mul_pos (by decide) (primorial_pos y)

theorem kerria_size (xp : 0<x) (small : x<64*kerriaM y) : kerriaE x<2^(4*y+20) := by
  have le : x+1≤1024*4^y := by
    unfold kerriaM at small
    have := primorial_le_four_pow y
    omega
  have sq := Nat.pow_le_pow_left le 2
  rw [show (1024:ℕ)=2^10 by decide,show (4:ℕ)=2^2 by decide,
      ←pow_mul,←pow_add,←pow_mul,show (10+2*y)*2=4*y+20 by omega] at sq
  unfold kerriaE
  nlinarith

theorem kerria_quadratic (large : 3≤y) (xp : 0<x) (small : x<64*kerriaM y)
    (div : kerriaM y∣x*(x+1)) : KerriaGood y (kerriaE x) := by
  have positive : 1<kerriaE x := by unfold kerriaE;omega
  have dv : 16*primorial y∣kerriaE x-1 := by
    rw [kerriaE,Nat.add_sub_cancel,show x^2+x=x*(x+1) by ring]
    exact div
  refine ⟨positive,?_,?_⟩
  · intro p pp hit
    have hi : y<p := by
      by_contra! le
      exact kerria_cofactor pp le dv (by omega) hit
    exact ⟨hi,kerria_residue (by omega) pp hit⟩
  intro n d S D free eq
  have ev : kerriaE x%16=1 := by
    have := dvd_trans (dvd_mul_right 16 (primorial y)) dv
    omega
  have hit : kerriaQ y∣padicValNat 2 n-padicValNat 2 n%16 := by
    rw [eq,ev]
    exact (kerria_product y).trans ((dvd_mul_left _ _).trans dv)
  by_contra! bad
  rw [←eq] at bad
  have alt := kerria_missing D free bad hit
  dsimp only at alt
  rw [eq,ev] at alt
  rcases alt with ⟨_,lo,_⟩|⟨_,big⟩
  · omega
  exact (Nat.not_le.mpr (kerria_size xp small)) ((Nat.pow_le_pow_right
    (by decide : 0<2) (by omega : 4*y+20≤1+4*y+20)).trans big)

#print axioms kerria_mp
#print axioms kerria_size
#print axioms kerria_quadratic

end FiveSeedForest
