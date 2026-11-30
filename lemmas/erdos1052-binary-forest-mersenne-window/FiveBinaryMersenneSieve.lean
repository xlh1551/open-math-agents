import FiveBinaryMersenneWindow
import Mathlib.NumberTheory.Fermat
namespace FiveSeedForest
open FiveNoFive Finset

/-- A proper exponent factor or a modular divisor of the Mersenne number. -/
def leafTest (v d m : ℕ) : Bool :=
  if m=0 then decide (1<d ∧ d<v ∧ d∣v)
  else decide (1<m ∧ m+2≤2^64 ∧ FermatIndexClosure.power 2 28 v m=1)

theorem leafTest_correct {v d m : ℕ} (lo : 64≤v) (hi : v<2^28) (passed : leafTest v d m=true) :
    ¬(2^v-1).Prime := by
  intro rp
  unfold leafTest at passed
  split at passed
  · obtain ⟨big,small,dv⟩:=of_decide_eq_true passed
    have prime:=(Nat.prime_of_pow_sub_one_prime (by omega : v≠1) rp).2
    rcases prime.eq_one_or_self_of_dvd d dv with eq|eq <;> omega
  · obtain ⟨big,bound,eq⟩:=of_decide_eq_true passed
    rw [FermatIndexClosure.power_eq hi] at eq
    have reg:=Nat.mod_add_div (2^v) m
    rw [eq] at reg
    have dvd : m∣2^v-1 := ⟨2^v/m,by omega⟩
    have size:=Nat.pow_le_pow_right (by decide : 0<2) lo
    rcases rp.eq_one_or_self_of_dvd m dvd with eq|eq <;> omega

/-- For any multiple c of b up to the square of b, a small checked exponent window
forces an odd repeated-prime contribution to the forest of the binary quotient. -/
theorem paid_of_window {n b c width : ℕ} {S : Finset ℕ} (D : Data n S)
    (bc : b<c) (divides : b∣c) (ca : c∣padicValNat 2 n) (cap : c≤b*b)
    (big : 64≤b) (fit : b*(b-1)+2<2^64) (bits : b*(b-1)+1<2^(width+1))
    (checks : ∀v : ℕ,b<v → v≤b+width → ¬(2^v-1).Prime) :
    ∃s∈S,0<charge (forest (ordinary n S) ((2^c+1)/(2^b+1))) s := by
  classical
  let F:=(2^c+1)/(2^b+1)
  let T:=forest (ordinary n S) F
  by_contra! no
  have unpaid : ∀s∈S,charge T s=0 := fun s sm => Nat.eq_zero_of_le_zero (no s sm)
  have res:=D.residue
  have odd:=(Nat.odd_iff.mpr (by omega : padicValNat 2 n%2=1)).of_dvd_nat ca
  have divc:=OddFiveSeeds.odd_divisor_seed (b:=2) odd divides
  have exactQ : (2^b+1)*F=2^c+1 := Nat.mul_div_cancel' divc
  have fd : F∣2^(padicValNat 2 n)+1 := (show F∣2^c+1 from exactQ ▸ dvd_mul_left _ _).trans (binary_lift D ca)
  have mag : 1<F := by
    have strict:=Nat.pow_lt_pow_right (by decide : 1<2) bc
    by_contra! low
    have z:=Nat.mul_le_mul_left (2^b+1) low
    omega
  have near : (2^b+1)*F=2^b*2^(c-b)+1 := by rw [←pow_add,Nat.add_sub_of_le bc.le,exactQ]
  obtain ⟨r,rm,v,rp,rv,hv,_,_,narrow⟩:=logarithmic_leaf D (by omega : 0<b) (Nat.sub_pos_of_lt bc) fd mag near unpaid
  have diff : c-b≤b*(b-1) := by rw [Nat.mul_sub,Nat.mul_one];omega
  have small:=narrow (by have := Nat.pow_le_pow_right (by decide : 0<2) big;omega)
  have stop : 2^(v-b)<2^(width+1) := lt_of_le_of_lt small (by omega)
  have short:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp stop
  exact checks v hv (by omega) (show (2^v-1).Prime by rwa [←rv,Nat.add_sub_cancel])
end FiveSeedForest
#print axioms FiveSeedForest.leafTest_correct
#print axioms FiveSeedForest.paid_of_window
