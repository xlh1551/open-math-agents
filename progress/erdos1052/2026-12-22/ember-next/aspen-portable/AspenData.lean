import AspenFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem aspen_exact_lift (odd : Odd q) (big : 1<q) (pos : 0<h) (low : h≤3)
    (nd : ¬q∣t) (eq : 2^r=1+q^h*t) :
    ∃z, ¬q∣z ∧ 2^(r*q^(3-h))=1+q^3*z := by
  have rise (k : ℕ) : ∃z, ¬q∣z ∧ 2^(r*q^k)=1+q^(h+k)*z := by
    induction k with
    | zero => exact ⟨t,nd,by simpa using eq⟩
    | succ k ih =>
      obtain ⟨v,nv,hv⟩ := ih
      obtain ⟨z,nz,hz⟩ := aspen_rise odd big (by omega : 0<h+k) hv nv
      exact ⟨z,nz,by rw [pow_succ q k,←mul_assoc];exact hz⟩
  simpa only [Nat.add_sub_of_le low] using rise (3-h)

theorem aspen_data (odd : Odd q) (nine : 9≤q) (u : ℕ) :
    ∃j H r D : ℕ, j≤q+2 ∧ 0<D ∧ r*D≤2*q^5 ∧ 2^r=1+H ∧
      let N := q^(2*j+1)
      let x := alderPoly (q^2) (2^u) (j+1)
      ¬N∣q*H*x ∧ N∣D*H*x ∧ N∣H^2*x := by
  have big : 1<q := by omega
  have qp : 0<q := by omega
  obtain ⟨h,t,start,nd,eq,cap⟩ := aspen_base odd big
  by_cases low : h≤3
  · obtain ⟨z,nz,hz⟩ := aspen_exact_lift odd big start low nd eq
    refine ⟨2,q^3*z,Nat.totient q*q^(3-h),q^2,by omega,by positivity,?_,hz,
      aspen_two odd rfl nz u,?_,?_⟩
    · have cost := Nat.mul_le_mul (Nat.totient_le q)
        (Nat.pow_le_pow_right qp (show 3-h≤2 by omega))
      have le := Nat.mul_le_mul_right (q^2) cost
      rw [show q*q^2*q^2=q^5 by ring] at le
      omega
    · apply dvd_mul_of_dvd_left
      rw [←mul_assoc,←pow_add]
      exact dvd_mul_right _ _
    apply dvd_mul_of_dvd_left
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow q (by decide)) _
  obtain ⟨j,le,miss,prev⟩ := aspen_index (H:=q^h*t) big rfl nd
  have dv := aspen_factor prev (2^u)
  refine ⟨j,q^h*t,Nat.totient q,(j+1)*q^3,by omega,by positivity,?_,eq,
    aspen_miss odd miss prev u,dv,aspen_square odd (by omega : 4≤h) rfl le dv⟩
  calc
    _ ≤ q*(2*q*q^3) := Nat.mul_le_mul (Nat.totient_le q)
      (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

#print axioms aspen_exact_lift
#print axioms aspen_data

end FiveSeedForest
