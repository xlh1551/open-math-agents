import EvenFivePairedSources
namespace EvenFiveSource

/-- Two order computations make the size of any companion grow with the
least prime factor of the Fermat index. -/
theorem index_chain {q r : ℕ} (qp : q.Prime) (qr : q%120=19) (ro : Odd r)
    (qd : q∣(2^(2^r)+1)+1) :
    ∃ w l : ℕ, w.Prime ∧ w∣r ∧ l.Prime ∧ l≠2 ∧ l≠3 ∧
      2*w∣l-1 ∧ 6*l∣q-1 ∧ orderOf (2:ZMod l)∣r ∧ 12*w+7≤q := by
  let k := 2^r-1
  have rpos : 0<r := by have := Nat.odd_iff.mp ro; omega
  have even : 2∣2^r := dvd_pow_self 2 rpos.ne'
  have pos := Nat.two_pow_pos r
  have ko : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have id : (2^(2^r)+1)+1=2*(2^k+1) := by
    dsimp [k]
    conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
    ring
  have sd : q∣2^k+1 := (qp.dvd_mul.mp (id ▸ qd)).resolve_left (fun d => by
    have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d; omega)
  let : Fact q.Prime := ⟨qp⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr sd
  push_cast at z
  have neg : (-2:ZMod q)^k=1 := by rw [ko.neg_pow]; linear_combination -z
  let d := orderOf (-2:ZMod q)
  have dk : d∣k := orderOf_dvd_of_pow_eq_one neg
  have q2 : (2:ZMod q)≠0 := by
    intro h
    have a : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<2) a
    omega
  have dq : d∣q-1 := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr q2)
  have dn : d≠1 := by
    intro de
    have ho := orderOf_eq_one_iff.mp de
    have z3 : ((3:ℕ):ZMod q)=0 := by push_cast; linear_combination -ho
    have dv := (ZMod.natCast_eq_zero_iff 3 q).mp z3
    have := Nat.le_of_dvd (by decide : 0<3) dv
    omega
  obtain ⟨l,lp,ld⟩ := Nat.exists_prime_and_dvd dn
  have lk := ld.trans dk
  have lq := ld.trans dq
  have l2 : l≠2 := by rintro rfl; exact ko.not_two_dvd_nat lk
  have l3 : l≠3 := by
    rintro rfl
    obtain ⟨j,jr⟩ := ro
    have md : 2^r ≡ 2 [MOD 3] := by
      have a := ((show 2^2 ≡ 1 [MOD 3] by decide).pow j).mul_right 2
      rw [jr,show 2*j+1=2*j+1 by rfl,pow_succ,pow_mul]
      simpa using a
    change 3∣2^r-1 at lk
    simp only [Nat.ModEq] at md
    omega
  let : Fact l.Prime := ⟨lp⟩
  have dvl : ((2:ZMod l)^r)=1 := by
    change l∣2^r-1 at lk
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr lk
    have c : (((2^r-1:ℕ):ℕ):ZMod l) = (2:ZMod l)^r-1 := by rw [Nat.cast_sub (by omega : 1≤2^r)]; push_cast; rfl
    rw [c] at z
    exact sub_eq_zero.mp z
  let j := orderOf (2:ZMod l)
  have jr : j∣r := orderOf_dvd_of_pow_eq_one dvl
  have nonzero : (2:ZMod l)≠0 := by
    intro eq
    have dv := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using eq)
    exact l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp dv)
  have jl : j∣l-1 := ZMod.orderOf_dvd_card_sub_one nonzero
  have nj : j≠1 := by
    intro eq
    have o := orderOf_eq_one_iff.mp eq
    have one : (1:ZMod l)=0 := by linear_combination o
    exact one_ne_zero one
  obtain ⟨w,wp,wj⟩ := Nat.exists_prime_and_dvd nj
  have wr := wj.trans jr
  have wl := wj.trans jl
  have wodd := ro.of_dvd_nat wr
  have lodd := Nat.odd_iff.mp (lp.odd_of_ne_two l2)
  have cp := Nat.coprime_two_left.mpr wodd
  have first : 2*w∣l-1 := cp.mul_dvd_of_dvd_of_dvd (by omega) wl
  have sixL : (6:ℕ).Coprime l := (Nat.Coprime.symm (lp.coprime_iff_not_dvd.mpr (by
    intro bad
    rcases lp.dvd_mul.mp (show l∣2*3 from bad) with u|u
    · exact l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp u)
    · exact l3 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_three).mp u))))
  have second : 6*l∣q-1 := sixL.mul_dvd_of_dvd_of_dvd (by omega) lq
  have lpos : 0<l-1 := by have := lp.two_le; omega
  have qpos : 0<q-1 := by have := qp.two_le; omega
  have lo := Nat.le_of_dvd lpos first
  have hi := Nat.le_of_dvd qpos second
  exact ⟨w,l,wp,wr,lp,l2,l3,first,second,jr,by omega⟩

#print axioms index_chain
end EvenFiveSource
