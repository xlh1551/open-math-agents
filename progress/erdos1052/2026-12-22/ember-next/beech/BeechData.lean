import BeechLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

def BeechPlan (q u R : ℕ) : Prop :=
  ∃j H r : ℕ, j≤q+2 ∧ r≤8*R ∧ 2^r=1+H ∧
    let N := q^(2*j+1)
    let x := alderPoly (q^2) (2^u) (j+1)
    N∣H^2*x ∧ ∀k : ℕ,0<k → k≤8 → ¬N∣k*(H*x)

theorem beech_third (odd : Odd q) (eq : 2^r=1+q^3*t) (nd : ¬q∣t)
    (cost : r≤8*B) (u : ℕ) : BeechPlan q u B := by
  refine ⟨2,q^3*t,r,by omega,cost,eq,?_,beech_peel odd (aspen_two odd rfl nd u)⟩
  apply dvd_mul_of_dvd_left
  rw [mul_pow,←pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow q (by decide)) _

theorem beech_second (odd : Odd q) (eq : 2^r=1+q^2*t) (nd : ¬q∣t)
    (cost : r≤B) (u : ℕ) : BeechPlan q u B := by
  by_cases ex : ∃d : ℕ,0<d ∧ d≤8 ∧ q∣d*t
  · obtain ⟨d,dp,dl,dv⟩ := ex
    obtain ⟨z,nz,hz⟩ := beech_lift odd eq nd dp dl dv
    exact beech_third odd hz nz (by rw [mul_comm r];exact Nat.mul_le_mul dl cost) u
  refine ⟨1,q^2*t,r,by omega,by omega,eq,?_,beech_first odd ex u⟩
  apply dvd_mul_of_dvd_left
  rw [mul_pow,←pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow q (by decide)) _

theorem beech_higher (odd : Odd q) (big : 1<q) (eq : 2^r=1+q^h*t) (nd : ¬q∣t)
    (low : 2≤h) (cap : h≤q) (cost : r≤B) (u : ℕ) : BeechPlan q u B := by
  by_cases two : h=2
  · subst h; exact beech_second odd eq nd cost u
  by_cases three : h=3
  · subst h; exact beech_third odd eq nd (by omega) u
  obtain ⟨j,le,miss,prev⟩ := aspen_index (H:=q^h*t) big rfl nd
  exact ⟨j,q^h*t,r,by omega,by omega,eq,
    aspen_square odd (by omega : 4≤h) rfl le (aspen_factor prev (2^u)),
    beech_peel odd (aspen_miss odd miss prev u)⟩

theorem beech_data (odd : Odd q) (nine : 9≤q) (u : ℕ) : BeechPlan q u (q^2) := by
  have big : 1<q := by omega
  obtain ⟨h,t,start,nd,eq,cap⟩ := aspen_base odd big
  have le := Nat.totient_le q
  by_cases one : h=1
  · subst h
    obtain ⟨z,nz,hz⟩ := aspen_rise odd big start eq nd
    exact beech_second odd hz nz (by rw [sq];exact Nat.mul_le_mul_right _ le) u
  exact beech_higher odd big eq nd (by omega) cap.le
    (le.trans (by simpa using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤2 by decide))) u

#print axioms beech_third
#print axioms beech_second
#print axioms beech_higher
#print axioms beech_data

end FiveSeedForest
