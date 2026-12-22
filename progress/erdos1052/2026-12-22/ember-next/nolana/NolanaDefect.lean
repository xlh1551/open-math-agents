import NolanaHorner

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ} {f g b M : ℕ → ℤ}


theorem nolana_defect (odd : Odd Q) (pp : p.Prime) (pq : p∣Q) (pn : ¬(p:ℤ)∣P)
    (pc : ¬(p:ℤ)∣γ) (α β : ℤ) (lp : 0<l) (le : L=2^l-1) (ql : Q∣L) (w : ℕ) :
    let b := ulmusCoeff α (β*Q) γ
    ∃ n : ℕ, 0<n ∧ n+2≤2*l ∧
      ¬(Q:ℤ)^(n+1)∣(L:ℤ)*(P*ulmusH Q (2^w) n b) ∧
      (Q:ℤ)^(n+1)∣((L*Q^2*(n+2):ℕ):ℤ)*(P*ulmusH Q (2^w) n b) := by
  intro b
  obtain ⟨n,np,hi,no,prior⟩ := nolana_first pp pq pn pc α β lp le ql
  refine ⟨n,np,hi,?_,?_⟩
  · rw [←mul_assoc]
    exact fun dv => no ((nolana_divides Q w n odd _ b prior).mp dv)
  have dv : (Q:ℤ)∣(L:ℤ)*P := dvd_mul_of_dvd_left (by exact_mod_cast ql) _
  have repair := nolana_repair α β γ ((L:ℤ)*P) n dv prior
  let fac := (Q:ℤ)^2*((n:ℤ)+2)
  have pre : ∀ i<n, (Q:ℤ)^(i+1)∣fac*((L:ℤ)*P)*b i := by
    intro i hi
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (prior i hi) _
  push_cast
  rw [show (L:ℤ)*Q^2*(n+2)*(P*ulmusH Q (2^w) n b)=
    fac*((L:ℤ)*P)*ulmusH Q (2^w) n b by unfold fac;ring]
  apply (nolana_divides Q w n odd _ b pre).mpr
  rw [mul_assoc]
  exact repair

#print axioms nolana_defect

end FiveSeedForest
