import EvenFiveSharpBudget
namespace EvenFiveOrders.Sharp

private theorem divides_own_seed {p d : ℕ} (pp : p.Prime) (dp : 0<d)
    (ord : orderOf (4:ZMod p)=2*d) : p∣4^d+1 := by
  let : Fact p.Prime := ⟨pp⟩
  have whole := pow_orderOf_eq_one (4:ZMod p)
  rw [ord,Nat.mul_comm,pow_mul] at whole
  have neg := (sq_eq_one_iff.mp whole).resolve_left (by
    intro one
    have dv := orderOf_dvd_of_pow_eq_one one
    rw [ord] at dv
    have := Nat.le_of_dvd dp dv
    omega)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination neg

private theorem order_at_five : orderOf (4:ZMod 5)=2 := by
  exact (orderOf_eq_iff (by decide : 0<2)).mpr ⟨by decide,fun k hk pos =>
    (by decide : ∀ i : Fin 2, i.val≠0 → (4:ZMod 5)^i.val≠1) ⟨k,hk⟩ pos.ne'⟩

/-- The three single-prime indices are genuine. The prime is uniquely
determined by the specified order, with no other restriction on p. -/
theorem single_prime_indices {p : ℕ} (pp : p.Prime) :
    (orderOf (4:ZMod p)=2 ↔ p=5) ∧
    (orderOf (4:ZMod p)=6 ↔ p=13) ∧
    (orderOf (4:ZMod p)=10 ↔ p=41) := by
  refine ⟨⟨fun eq => (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp
    (divides_own_seed (d:=1) pp (by decide) eq), by rintro rfl; exact order_at_five⟩,?_,?_⟩
  · constructor
    · intro eq
      have dv := divides_own_seed (d:=3) pp (by decide) eq
      change p∣5*13 at dv
      rcases pp.dvd_mul.mp dv with f | q
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp f
        have := order_at_five
        omega
      · exact (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp q
    · rintro rfl
      exact (orderOf_eq_iff (by decide : 0<6)).mpr ⟨by decide,fun k hk pos =>
        (by decide : ∀ i : Fin 6, i.val≠0 → (4:ZMod 13)^i.val≠1) ⟨k,hk⟩ pos.ne'⟩
  · constructor
    · intro eq
      have dv := divides_own_seed (d:=5) pp (by decide) eq
      change p∣5^2*41 at dv
      rcases pp.dvd_mul.mp dv with f | q
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp (pp.dvd_of_dvd_pow f)
        have := order_at_five
        omega
      · exact (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp q
    · rintro rfl
      exact (orderOf_eq_iff (by decide : 0<10)).mpr ⟨by decide,fun k hk pos =>
        (by decide : ∀ i : Fin 10, i.val≠0 → (4:ZMod 41)^i.val≠1) ⟨k,hk⟩ pos.ne'⟩

theorem two_binary_orders {n t d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (hm : padicValNat 2 n=2*t) (ht : Odd t) (hd : d∣t) (big : 7≤d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣2^(padicValNat 2 n)+1 ∧ q∣2^(padicValNat 2 n)+1 ∧
      orderOf (2:ZMod p)=4*d ∧ orderOf (2:ZMod q)=4*d := by
  obtain ⟨p,q,pp,qp,ne,pd,qd,po,qo⟩ := two_orders h hs hm ht hd big
  have lift {s : ℕ} (ord : orderOf (4:ZMod s)=2*d) : orderOf (2:ZMod s)=4*d :=
    lift_order (2:ZMod s) 1 d (by norm_num at ord ⊢; exact ord)
  rw [hm,pow_mul]
  exact ⟨p,q,pp,qp,ne,pd,qd,lift po,lift qo⟩

#print axioms single_prime_indices
#print axioms two_binary_orders
end EvenFiveOrders.Sharp
