import FernForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def fernLift (t u r : ℕ) :=
  let Q := Nat.sqrt (4*2^u)
  Q - ((Q-r)%2^t)

noncomputable def fernSet (M s : ℕ) :=
  (((range (8*s+72) ×ˢ edelSet (2*s+20)).image
    (fun p => fernLift (2*s+20) p.1 p.2))).filter (fun q => q≤2^M)

noncomputable def fernBand (M : ℕ) := laurelBand M (fernSet M (Nat.log 2 M))

theorem fern_lift (disc : q^2≤4*2^u) (close : Nat.sqrt (4*2^u)<q+2^t) :
    fernLift t u (q%2^t)=q := by
  let Q := Nat.sqrt (4*2^u)
  have le : q≤Q := Nat.le_sqrt.mpr (by rwa [←sq])
  have eq : Q-q%2^t=Q-q+2^t*(q/2^t) := by have := Nat.mod_add_div q (2^t);omega
  change Q-((Q-q%2^t)%2^t)=q
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show Q-q<2^t by unfold Q;omega)]
  omega

theorem fern_read (legal : EdelPath d) (big : 1<d) (odd : Odd d)
    (eq : 2^u*D^2+1=d*q) (small : q<2^u) (t : ℕ) : q%2^t∈edelSet t := by
  let k := min u t
  have md : d*q ≡ 1 [MOD 2^k] := by
    rw [←eq]
    have z : 2^u*D^2 ≡ 0 [MOD 2^k] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_left _ _)) _)
    simpa using z.add_right 1
  have hit : d*(q%2^t) ≡ 1 [MOD 2^k] :=
    (((Nat.mod_modEq q (2^t)).of_dvd (pow_dvd_pow _ (min_le_right u t))).mul_left d).trans md
  apply edel_set_mem (min_le_right u t) legal big odd _ hit
  rcases le_total u t with h|h
  · rw [min_eq_left h]
    exact (Nat.mod_le _ _).trans_lt small
  rw [min_eq_right h]
  exact Nat.mod_lt _ (by positivity)

#print axioms fern_lift
#print axioms fern_read

end FiveSeedForest
