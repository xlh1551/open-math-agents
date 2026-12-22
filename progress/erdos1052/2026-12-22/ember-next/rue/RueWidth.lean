import RueBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_linear (a : ℕ) : 4*a≤2^a+4 := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases small : a<2
    · interval_cases a <;> decide
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤a by omega)
    rw [pow_succ]
    omega

theorem rue_below (bad : PoppyBad e d) (ep : e.Prime) (large : 56≤a)
    (cp : 1≤c) (small : c≤15) (form : e+c=2^a) (cl : c≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+445 := by
  intro s
  have log : s+1=a := hyssop_log (by omega) cp small form
  by_cases long : 2*a≤e-2*bayWidth d+1
  · have := rue_linear (Nat.log 2 s)
    have := Nat.pow_log_le_self 2 (by omega : s≠0)
    omega
  have path := quinoa_path bad
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have shift := (hyssop_shift D free ep large cp small form).resolve_left (Nat.not_le.mpr fail)
  obtain ⟨m,q,k,H⟩ := ginger_data D free ep fail
  have res := D.residue
  let u := padicValNat 2 n-2*bayWidth d
  have lo : a+47≤u := by unfold u;unfold s at log;omega
  obtain ⟨r,range⟩ := Nat.exists_eq_add_of_le (show a≤u by omega)
  have hi : r+3≤a := by
    have := H.witness.lower.split
    unfold u at range
    omega
  have step := rue_record H path res large cp small form range (by omega) hi cl
  have := quinoa_log (s:=s) step (by omega) (by unfold u at range;omega)
  unfold u at range
  omega

#print axioms rue_linear
#print axioms rue_below

end FiveSeedForest
