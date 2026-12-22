import QuamoclitUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rh_table : ∀ p∈oxalList, ∀ r∈List.range 3,
    (3*p+r)%4=0 → (3*p+r)%60∈[0,4,32] := by
  decide +kernel

theorem rh_window (mem : p%240∈oxalList) (eq : p=4*V/3) :
    V%15=0 ∨ V%15=1 ∨ V%15=8 := by
  have small := Nat.mod_lt (4*V) (by decide : 0<3)
  have sum := Nat.mod_add_div (4*V) 3
  have hit := rh_table _ mem _ (List.mem_range.mpr small) (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  omega

theorem rh_avoid (D : Waterlily d j h m q) (phase : QmPhase w q)
    (wm : m=w+2) (scale : 4*U=9*2^w) (ne : q≠U) :
    2*(q+U)≤4*(elmDistance q U)^2 := by
  by_contra! near
  have id : 3^2*(2^w)^2*q=4*q*U*2^(m-2) := by
    rw [show m-2=w by omega]
    nlinarith only [congrArg (fun v : ℕ => q*v*2^w) scale]
  obtain ⟨V,sum,cut⟩ := qm_read D (by decide : 0<3) (by decide : 1≤2) (by omega)
    id ne near
  have mem := oxal_window D.legal (j-h-(w+2))
  have win := rh_window mem cut
  have ph := (waterlily_phase D w).mul_left 3
  rw [←mul_assoc,←sum,Nat.ModEq] at ph
  unfold QmPhase at phase
  omega

#print axioms rh_table
#print axioms rh_window
#print axioms rh_avoid

end FiveSeedForest
