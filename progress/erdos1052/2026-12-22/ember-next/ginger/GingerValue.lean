import GingerData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- A residue determined entirely by the exponent and distance. -/
def gingerQ (e u : ℕ) :=
  let v := 2^((u+3)/2)
  let a := if e%8=1 ∨ e%8=7 then 3+2^u-v else 3+2^u+v
  (a-e*xenonK e u)%(120*e)

theorem ginger_value (W : XenonWitness e d j h u q k) (lim : q<120*e) :
    gingerQ e u=q := by
  let v := 2^((u+3)/2)
  let a := if e%8=1 ∨ e%8=7 then 3+2^u-v else 3+2^u+v
  have eq : a=q+e*k := by
    unfold a v
    rcases W.eq with ⟨plus,step⟩|⟨minus,step⟩
    · rw [if_pos plus];omega
    rw [if_neg (by omega)];omega
  have split : e*k=e*xenonK e u+(k/120)*(120*e) := by
    have r := Nat.mod_add_div k 120
    rw [W.exactK] at r
    calc
      e*k=e*(xenonK e u+120*(k/120)) := by rw [r]
      _=_ := by ring
  change (a-e*xenonK e u)%(120*e)=q
  rw [eq,split,show q+(e*xenonK e u+k/120*(120*e))-e*xenonK e u=q+k/120*(120*e) by omega,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lim]

theorem ginger_recover (H : GingerRecord e d j h u g m q k) (pos : 0<e)
    (bound : u+g≤2*Nat.log 2 e+12) : gingerQ e u=q := by
  have sc := H.scale
  have step := Nat.pow_le_pow_right (by decide : 0<2) (show m≤Nat.log 2 e+6 by omega)
  rw [pow_add] at step
  have base := Nat.pow_log_le_self 2 pos.ne'
  have le := H.upper
  exact ginger_value H.witness (by omega)

theorem ginger_height_code (H : GingerRecord e d j h u g m q k) :
    let L := Nat.log 2 q
    m=if (2*(L+1)+8-(u%8))%8=e%8 then L+1 else L+2 := by
  intro L
  have lt := H.upper
  have gt := H.lower
  have qp : q≠0 := (lt_of_le_of_lt (Nat.zero_le _) gt).ne'
  have ub : L<m := (Nat.log_lt_iff_lt_pow (by decide : 1<2) qp).mpr lt
  have lb : m-2≤L := Nat.le_log_of_pow_le (by decide : 1<2) gt.le
  have oh := H.odd
  have sc := H.scale
  have gr := H.grade
  split <;> omega

#print axioms ginger_value
#print axioms ginger_recover
#print axioms ginger_height_code

end FiveSeedForest
