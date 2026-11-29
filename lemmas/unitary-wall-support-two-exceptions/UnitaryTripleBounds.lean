import UnitaryDivisorRectangle
namespace UnitaryFixedSupport

def tripleBound (X Y : ℕ) : ℕ :=
  2*(X*(7*X+1))*(Y*(7*X))+X*(7*X+1)

private theorem bound_first_two {A B C X Y : ℕ} (ap : 0<A) (bp : 0<B) (cp : 0<C)
    (xp : 0<X) (yp : 0<Y) (ab : A≤B) (ac : A≤C)
    (bal : (A+1)*(B+1)*(C+1)*X=2*(A*B*C)*Y) :
    A≤tripleBound X Y ∧ B≤tripleBound X Y ∧ C≤tripleBound X Y := by
  let K := 2*Y-X
  have gap : X<2*Y := by
    by_contra! no
    have cap := Nat.mul_le_mul_left (A*B*C) no
    nlinarith only [bal,cap,xp,Nat.zero_le (A*B*X),Nat.zero_le (A*C*X),Nat.zero_le (B*C*X),
      Nat.zero_le (A*X),Nat.zero_le (B*X),Nat.zero_le (C*X)]
  have kp : 0<K := by dsimp [K];omega
  have eq : K+X=2*Y := Nat.sub_add_cancel gap.le
  have whole : (K*A)*(B*C)=(A*B+A*C+B*C+A+B+C+1)*X := by
    nlinarith only [bal,congrArg (fun v : ℕ => v*(A*B*C)) eq]
  have bound : A*B+A*C+B*C+A+B+C+1≤7*(B*C) := by
    have t1 := Nat.mul_le_mul_right B ac
    have t2 := Nat.mul_le_mul_right C ab
    have t3 : B≤B*C := Nat.le_mul_of_pos_right B cp
    have t4 : C≤B*C := Nat.le_mul_of_pos_left C bp
    have t5 := ab.trans t3
    rw [Nat.mul_comm C B] at t1
    omega
  have small : A≤7*X := by
    have cap := Nat.mul_le_mul_right X bound
    rw [←whole,show 7*(B*C)*X=(7*X)*(B*C) by ring] at cap
    have h1 := Nat.le_of_mul_le_mul_right cap (Nat.mul_pos bp cp)
    exact (Nat.le_mul_of_pos_left A kp).trans h1
  have two : (B+1)*(C+1)*(X*(A+1))=2*(B*C)*(Y*A) := by
    calc _ = (A+1)*(B+1)*(C+1)*X := by ring
         _ = _ := bal.trans (by ring)
  obtain ⟨_,_,_,_,_,_,hb,hc⟩ := enumerate_power_pairs bp cp (by positivity) (by positivity) two
  have L : 2*(X*(A+1))*(Y*A)+X*(A+1)≤tripleBound X Y := by
    unfold tripleBound
    gcongr
  exact ⟨ab.trans (hb.trans L),hb.trans L,hc.trans L⟩

theorem triple_power_bound {A B C X Y : ℕ} (ap : 0<A) (bp : 0<B) (cp : 0<C)
    (xp : 0<X) (yp : 0<Y)
    (bal : (A+1)*(B+1)*(C+1)*X=2*(A*B*C)*Y) : A≤tripleBound X Y := by
  by_cases ab : A≤B
  · by_cases ac : A≤C
    · exact (bound_first_two ap bp cp xp yp ab ac bal).1
    · exact (bound_first_two cp ap bp xp yp (by omega) (by omega) (by
        simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bal)).2.1
  · by_cases bc : B≤C
    · exact (bound_first_two bp ap cp xp yp (by omega) bc (by
        simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bal)).2.1
    · exact (bound_first_two cp ap bp xp yp (by omega) (by omega) (by
        simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bal)).2.1

theorem smaller_odd_block {B C T H : ℕ} (bp : 0<B) (cp : 0<C) (tp : 0<T) (bc : B≤C)
    (bal : (B+1)*(C+1)*T=H*(B*C)) :
    T<H ∧ B≤(3*T)/(H-T) ∧ 0<(H-T)*B-T ∧ ((H-T)*B-T)*C=T*(B+1) := by
  have gap : T<H := by
    by_contra! no
    have cap := Nat.mul_le_mul_right (B*C) no
    nlinarith only [cap,bal,tp,Nat.zero_le (B*T),Nat.zero_le (C*T)]
  have eq := Nat.sub_add_cancel gap.le
  have whole : ((H-T)*B)*C=T*(B+C+1) := by
    nlinarith only [bal,congrArg (fun t : ℕ => t*(B*C)) eq]
  have bound : B+C+1≤3*C := by omega
  have cap := Nat.mul_le_mul_left T bound
  rw [←whole,show T*(3*C)=(3*T)*C by ring] at cap
  have ub := Nat.le_of_mul_le_mul_right cap cp
  have gt : T<(H-T)*B := by
    by_contra! no
    have c := Nat.mul_le_mul_right C no
    nlinarith only [c,whole,tp,Nat.zero_le (T*B)]
  refine ⟨gap,(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using ub),by omega,?_⟩
  nlinarith only [whole,congrArg (fun t : ℕ => t*C) (Nat.sub_add_cancel gt.le)]

end UnitaryFixedSupport
