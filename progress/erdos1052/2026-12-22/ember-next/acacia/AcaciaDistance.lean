import AcaciaSides

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acacia_middle (near : 2^c<2*d) (pos : 1≤elmDistance d (2^c))
    (df : d*f=2^e+1) (half : e=2*c) :
    2^(4*c)≤32*2^e*elmDistance d (2^c)^4 := by
  rw [half,mul_comm 2 c,pow_mul] at df
  have sum : 2*2^c≤d+f := by
    by_contra! lt
    have sq := Nat.pow_le_pow_left lt.le 2
    nlinarith only [sq,df,yew_square d f,Nat.zero_le (elmDistance d f^2)]
  obtain ⟨q,link⟩ := Nat.exists_eq_add_of_le sum
  have eq : 2^0*elmDistance d (2^c)^2+1=d*q := by
    rw [pow_zero,one_mul]
    nlinarith only [df,yew_square d (2^c),congrArg (fun x => d*x) link]
  have qp : 0<q := by by_contra! h;rw [show q=0 by omega,mul_zero] at eq;omega
  exact acacia_down_fourth near pos eq (by rw [pow_zero];nlinarith) (by omega)

theorem acacia_distance (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (c : ℕ) :
    2^(4*c)≤32*2^e*elmDistance d (2^c)^4 ∨ AcaciaPair e d c := by
  have ep : 0<e := by by_contra! h;rw [show e=0 by omega,pow_zero] at proper;omega
  by_cases far : 2^c≤2*elmDistance d (2^c)
  · left
    rw [mul_comm 4 c,pow_mul]
    apply (Nat.pow_le_pow_left far 4).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by have := (show 0<2^e by positivity);omega)
  have near : 2^c<2*d := by unfold elmDistance at far;omega
  have le : c≤e := by
    by_contra! h
    have wide := Nat.pow_le_pow_right (by decide : 0<2) (show e+1≤c by omega)
    rw [pow_succ] at wide
    omega
  obtain ⟨f,df⟩ := dv
  have other : 1<f := by
    rw [df] at proper
    exact lt_of_not_ge (fun h => proper.not_ge ((Nat.mul_le_mul_left _ h).trans (mul_one _).le))
  have pos := acacia_positive big df.symm ep c
  rcases lt_trichotomy e (2*c) with up|half|down
  · obtain ⟨q,ex,one,two⟩ := yew_identity (a:=e-c) (c:=c) df.symm (by omega) (by omega)
    rcases acacia_pair other df.symm (by omega) (by omega) two with bound | pair
    · exact Or.inl (acacia_up_fourth (acacia_upper (by omega) other near pos ex one two) bound (by omega))
    exact Or.inr pair.1
  · exact Or.inl (acacia_middle near pos df.symm half)
  have link : f*d=2^e+1 := (mul_comm _ _).trans df.symm
  obtain ⟨q,_,_,two⟩ := yew_identity (a:=c) (c:=e-c) link (by omega) (by omega)
  rcases acacia_pair big link (by omega) (by omega) two with bound | pair
  · exact Or.inl (acacia_down_fourth near pos two bound (by omega))
  exact Or.inr pair.2

theorem acacia_all (avoid : ¬3∣e) (big : 1<d) (dv : d∣2^e+1)
    (proper : d<2^e+1) (c : ℕ) :
    2^(4*c)≤32*2^e*elmDistance d (2^c)^4 := by
  rcases acacia_distance big dv proper c with bound | ⟨u,_,eq,_⟩
  · exact bound
  exact (avoid ⟨u,eq⟩).elim

#print axioms acacia_middle
#print axioms acacia_distance
#print axioms acacia_all

end FiveSeedForest
