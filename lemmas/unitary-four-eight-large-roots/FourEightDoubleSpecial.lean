import FourEightPrimitiveCofactor
namespace FourEightSupplier
open EvenFiveSource

theorem block_parent {S : Finset ℕ} (C : Closed S) {v r a : ℕ}
    (rp : r.Prime) (r2 : r≠2) (r5 : r≠5) (aM : a∈required++[313])
    (dv : r∣v+1) (da : r∣a+1) (lo : a<v) : v∈S → False :=
  fun vm => (Nat.ne_of_gt lo) (C.unique vm (C.fixed aM) rp r2 r5 dv da)

theorem seed_large {d : ℕ} (big : 4≤d) : 625^4≤625^d :=
  Nat.pow_le_pow_right (by decide) big

private theorem special_arithmetic {d v : ℕ} (big : 4≤d)
    (rem : 625^d%7=4) (eqn : 625^d+1=(626*3996793)*v) : 13<v ∧ 7∣v+1 := by
  constructor
  · by_contra! small
    have hi := Nat.mul_le_mul_left (626*3996793) small
    rw [←eqn] at hi
    have lo := seed_large big
    clear eqn rem
    omega
  · have r7 := congrArg (fun k : ℕ => k%7) eqn
    change (625^d+1)%7=((626*3996793)*v)%7 at r7
    rw [Nat.add_mod,Nat.mul_mod,rem] at r7
    clear eqn rem big
    omega

theorem two_for_55511 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (C : Closed (simple n)) (dv : 55511∣n.factorization 5/4) :
    ∃ p q : ℕ, p≠q ∧ largeWitness n 55511 p ∧ largeWitness n 55511 q := by
  let d : ℕ := 55511
  have ro : Odd d := by decide
  have fa : 626∣625^d+1 := by simpa only [one_pow] using ro.nat_add_dvd_pow_add_pow 625 1
  have fb : 3996793∣625^d+1 := by
    rw [show (625:ℕ)=5^4 by decide,←pow_mul,Nat.add_comm]
    exact divisor_of_power (fuel:=18) (by decide) (by decide) (by decide +kernel)
  have prod := (by decide : Nat.Coprime 626 3996793).mul_dvd_of_dvd_of_dvd fa fb
  obtain ⟨v,eqn⟩ := prod
  have rem : 625^d%7=4 := by
    rw [←FermatIndexClosure.power_eq (by decide : d<2^16)]
    decide +kernel
  obtain ⟨vb,seven⟩ := special_arithmetic (by decide : 4≤d) rem eqn
  exact double_from_cofactor h hs four C (by norm_num : Nat.Prime 55511) dv eqn
    (dvd_mul_right _ _) (Or.inl (dvd_mul_left _ _)) ((by decide : 1<13).trans vb)
    (block_parent C (by decide : Nat.Prime 7) (by decide) (by decide)
      (by decide : 13∈required++[313]) seven (by decide) vb)

end FourEightSupplier
