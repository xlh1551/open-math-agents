import UnitaryFixedSupportResult
namespace UnitaryFixedSupport

/-- Integer factor pairs for a prescribed simple-prime contribution. -/
theorem divisor_rectangle {A B X Y : ℕ} (ap : 0<A) (bp : 0<B) (xp : 0<X) (yp : 0<Y)
    (eq : (A+1)*(B+1)*X=2*(A*B)*Y) :
    let K := 2*Y-X
    0<K ∧ ∃ u v : ℕ, 0<u ∧ 0<v ∧ u*v=2*X*Y ∧ K*A=u+X ∧ K*B=v+X := by
  let K := 2*Y-X
  have xy : X<2*Y := by
    by_contra! bad
    have cap := Nat.mul_le_mul_left (A*B) bad
    nlinarith only [cap,eq,xp,Nat.zero_le (A*X),Nat.zero_le (B*X)]
  have kp : 0<K := by dsimp [K];omega
  have kred : K+X=2*Y := Nat.sub_add_cancel xy.le
  have whole : K*(A*B)=X*(A+B+1) := by
    nlinarith only [eq,congrArg (fun t : ℕ => t*(A*B)) kred]
  have ua : X<K*A := by
    by_contra! lo
    have cap := Nat.mul_le_mul_right B lo
    nlinarith only [cap,whole,Nat.zero_le (X*A),xp]
  have vb : X<K*B := by
    by_contra! lo
    have cap := Nat.mul_le_mul_left A lo
    nlinarith only [cap,whole,Nat.zero_le (X*B),xp]
  refine ⟨kp,K*A-X,K*B-X,by omega,by omega,?_,(Nat.sub_add_cancel ua.le).symm,(Nat.sub_add_cancel vb.le).symm⟩
  zify [ua.le,vb.le] at whole kred ⊢
  linear_combination (K:ℤ)*whole+(X:ℤ)*kred

/-- Both unknown prime powers occur in a finite list indexed by divisors of 2XY. -/
theorem enumerate_power_pairs {A B X Y : ℕ} (ap : 0<A) (bp : 0<B) (xp : 0<X) (yp : 0<Y)
    (eq : (A+1)*(B+1)*X=2*(A*B)*Y) :
    let K := 2*Y-X
    let D := 2*X*Y
    ∃ u∈D.divisors, K∣u+X ∧ K∣D/u+X ∧ A=(u+X)/K ∧ B=(D/u+X)/K ∧
      A≤D+X ∧ B≤D+X := by
  let K := 2*Y-X
  let D := 2*X*Y
  obtain ⟨kp,u,v,up,vp,uv,ka,kb⟩ := divisor_rectangle ap bp xp yp eq
  change 0<K at kp
  change K*A=u+X at ka
  change K*B=v+X at kb
  change u*v=D at uv
  have ud : u∣D := ⟨v,uv.symm⟩
  have vd : v∣D := ⟨u,uv.symm.trans (Nat.mul_comm ..)⟩
  have dp : 0<D := by dsimp [D];positivity
  have other : D/u=v := by rw [←uv,Nat.mul_div_cancel_left _ up]
  refine ⟨u,Nat.mem_divisors.mpr ⟨ud,dp.ne'⟩,⟨A,ka.symm⟩,?_,?_,?_,?_,?_⟩
  · rw [other];exact ⟨B,kb.symm⟩
  · rw [←ka,Nat.mul_div_cancel_left _ kp]
  · rw [other,←kb,Nat.mul_div_cancel_left _ kp]
  · have := Nat.le_of_dvd dp ud
    have h := Nat.mul_le_mul_right A kp
    omega
  · have := Nat.le_of_dvd dp vd
    have h := Nat.mul_le_mul_right B kp
    omega

end UnitaryFixedSupport
