import HollyWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem holly_base (big : 1<q) (pos : 0<r) (dv : q^2∣2^r-1) :
    ∃h t : ℕ, 2≤h ∧ h<r ∧ q^h<2^r ∧ ¬q∣t ∧ 2^r=1+q^h*t := by
  have high : 1<2^r := one_lt_pow₀ (by decide) pos.ne'
  have nz : 2^r-1≠0 := by omega
  let h := padicValNat q (2^r-1)
  let t := Nat.divMaxPow (2^r-1) q
  have lo : 2≤h := (Nat.pow_dvd_iff_le_padicValNat big.ne' nz).mp dv
  have nd : ¬q∣t := Nat.not_dvd_divMaxPow big nz
  have eq : 2^r=1+q^h*t := by unfold h t;rw [Nat.pow_padicValNat_mul_divMaxPow];omega
  have tp : 0<t := Nat.pos_of_ne_zero (fun z => nd (z ▸ dvd_zero q))
  have cap : q^h<2^r := by have := Nat.le_mul_of_pos_right (q^h) tp;omega
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by omega : 2≤q) h).trans_lt cap)
  exact ⟨h,t,lo,hh,cap,nd,eq⟩

theorem holly_raise (pos : 0<r) (dv : q∣2^r-1) : q^2∣2^(r*q)-1 := by
  obtain ⟨t,ht⟩ := dv
  have high : 1<2^r := one_lt_pow₀ (by decide) pos.ne'
  obtain ⟨y,eq⟩ := hazel_binomial (q*t) q
  rw [pow_mul,show 2^r=1+q*t by omega,eq]
  refine ⟨t+t^2*y,?_⟩
  rw [add_assoc,Nat.add_sub_cancel_left]
  ring

theorem holly_pattern (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (pos : 0<r) (dv : q^2∣2^r-1) (high : 1040*r≤u) :
    ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
  have odd := beech_odd eq (by omega)
  have qp : 0<q := by omega
  obtain ⟨h,t,lo,hr,cap,nd,base⟩ := holly_base (by omega : 1<q) pos dv
  have width : q≤2^r := by
    have := Nat.pow_le_pow_right qp (show 1≤h by omega)
    rw [pow_one] at this
    omega
  have third (s z : ℕ) (cost : s≤8*r) (nz : ¬q∣z) (step : 2^s=1+q^3*z) :
      ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
    have size := holly_size (j:=2) qp cap (by omega)
    apply holly_expose nine eq pos high width (by omega) size cost step _
      (beech_peel odd (aspen_two odd rfl nz u))
    apply dvd_mul_of_dvd_left
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow q (by decide)) _
  by_cases two : h=2
  · subst h
    by_cases ex : ∃d : ℕ,0<d ∧ d≤8 ∧ q∣d*t
    · obtain ⟨d,dp,dl,hit⟩ := ex
      obtain ⟨z,nz,hz⟩ := beech_lift odd base nd dp dl hit
      exact third _ _ (by rw [mul_comm r];exact Nat.mul_le_mul_right _ dl) nz hz
    have size := holly_size (j:=1) qp cap (by omega)
    apply holly_expose nine eq pos high width (by omega) size (by omega) base _
      (beech_first odd ex u)
    apply dvd_mul_of_dvd_left
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow q (by decide)) _
  by_cases three : h=3
  · subst h; exact third _ _ (by omega) nd base
  obtain ⟨j,le,miss,prev⟩ := aspen_index (H:=q^h*t) (by omega : 1<q) rfl nd
  have size := holly_size (j:=j) qp cap (by omega)
  exact holly_expose nine eq pos high width (by omega) size (by omega) base
    (aspen_square odd (by omega : 4≤h) rfl le (aspen_factor prev (2^u)))
    (beech_peel odd (aspen_miss odd miss prev u))

#print axioms holly_base
#print axioms holly_raise
#print axioms holly_pattern

end FiveSeedForest
