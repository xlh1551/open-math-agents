import WoodruffPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def xenonSign (e : ℕ) : ℕ := if e%8=1 ∨ e%8=7 then 14 else 1

def xenonTerm (e u : ℕ) : ℕ :=
  2+14*2^(e%4)+(2^(e%8/2)+xenonSign e)*2^((u%8+3)/2)

def xenonK (e u : ℕ) : ℕ :=
  ((e%120)^3*(90+16*xenonTerm e u))%120

theorem xenon_four (res : e%6=1) (five : ¬5∣e) : e^4 ≡ 1 [MOD 120] := by
  have tab : ∀ r : Fin 120, r.val%6=1 → r.val%5≠0 → r.val^4%120=1 := by decide +kernel
  have base : e ≡ e%120 [MOD 120] := by unfold Nat.ModEq;rw [Nat.mod_mod]
  exact (base.pow 4).trans (tab ⟨e%120,Nat.mod_lt _ (by decide)⟩ (by dsimp;omega)
    (by dsimp;omega))

theorem xenon_crt (res : e%6=1) (five : ¬5∣e) (eight : e*k%8=2)
    (small : e*k ≡ xenonTerm e u [MOD 15]) : k%120=xenonK e u := by
  have md : e*k ≡ 90+16*xenonTerm e u [MOD 120] := by
    unfold Nat.ModEq at *
    omega
  have base : e ≡ e%120 [MOD 120] := by unfold Nat.ModEq;rw [Nat.mod_mod]
  have lhs := (xenon_four res five).symm.mul_right k
  rw [one_mul,pow_succ, mul_assoc] at lhs
  exact lhs.trans ((base.pow 3).mul md)

theorem xenon_period (eq : a%4=b%4) : 2^a ≡ 2^b [MOD 15] := by
  have reduce (x : ℕ) : 2^x ≡ 2^(x%4) [MOD 15] := by
    have aux := ((show 2^4 ≡ 1 [MOD 15] by decide).pow (x/4)).mul_left (2^(x%4))
    rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at aux
    exact aux
  exact (reduce a).trans (by rw [eq];exact (reduce b).symm)

#print axioms xenon_four
#print axioms xenon_crt
#print axioms xenon_period

end FiveSeedForest
