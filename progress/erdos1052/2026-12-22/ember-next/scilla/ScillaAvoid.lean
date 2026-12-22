import ScillaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem scilla_avoid (D : Waterlily d j h m q) (phase : QmPhase w q)
    (wm : m=w+2) (wp : 5≤w) (sc : 16*U=49*2^w)
    (ne : q≠U) (seven : q%7≠0) :
    2*(q+U)≤32*(elmDistance q U)^2 := by
  by_contra! near
  have pw : 2^w=2*2^(w-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have id : 7^2*(2^(w-1))^2*q=4*q*U*2^(m-2) := by
    rw [show m-2=w by omega]
    rw [pw] at sc ⊢
    nlinarith only [congrArg (fun x : ℕ => x*q*2^(w-1)) sc]
  obtain ⟨V,sum,cut⟩ := qm_read D (by decide : 0<7) (by decide : 1≤5)
    (by omega) id ne near
  let i := j-h-(w-1+5)
  have hp := oxal_window D.legal i
  have hh := oxal_window D.legal (i+1)
  rw [pow_succ,←Nat.div_div_eq_div_mul] at hh
  have sv : V%7≠0 := by
    have dvd : 7∣7*2^h*2^(w-1) := dvd_mul_of_dvd_left (dvd_mul_right 7 _) _
    omega
  have hit := scilla_window hp hh cut sv
  have ph := (waterlily_phase D (w-1)).mul_left 7
  rw [←mul_assoc,←sum,Nat.ModEq] at ph
  unfold QmPhase at phase
  omega

theorem scilla_gap (D : Waterlily d j h m q) (phase : QmPhase w q)
    (wm : m=w+2) (wp : 5≤w) (oq : q%2=1) (seven : q%7≠0) :
    let U := 49*2^(w-4)
    q+U<16*(elmDistance q U)^2 := by
  dsimp only
  have sc : 16*(49*2^(w-4))=49*2^w := by
    rw [mul_left_comm,show (16:ℕ)=2^4 by decide,←pow_add,Nat.add_sub_of_le (by omega)]
  have dv := dvd_pow_self 2 (show w-4≠0 by omega)
  have bnd := scilla_avoid D phase wm wp sc (by omega) seven
  omega

#print axioms scilla_avoid
#print axioms scilla_gap

end FiveSeedForest
