import OddFivePrimitiveDivisors

namespace EvenFiveOrders
open Polynomial OddFiveSeeds

/-- The even base two also has all its odd-index primitive divisors when
the positive seed is squarefree. No odd-prime factor can be lost at two. -/
theorem binary_primitive {u : ℕ} (hu : Odd u) (sq : Squarefree (2^u+1)) :
    PrimitiveSeeds 2 u := by
  intro d hd
  have up : 0<u := by have := Nat.odd_iff.mp hu; omega
  have dp := Nat.pos_of_dvd_of_pos hd up
  let F := (cyclotomic (2*d) ℤ).eval 2
  have proper : d∈(2*d).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩
  have pol := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  have val := eval_dvd (x:=(2:ℤ)) pol
  simp only [eval_mul,eval_sub,eval_one,eval_X,eval_pow] at val
  have id : (2:ℤ)^(2*d)-1=(2^d-1)*(2^d+1) := by rw [Nat.mul_comm 2 d,pow_mul]; ring
  rw [id] at val
  have pos := one_lt_pow₀ (by decide : (1:ℤ)<2) dp.ne'
  have dv := (mul_dvd_mul_iff_left (sub_ne_zero.mpr pos.ne')).mp val
  have fs : F.natAbs∣2^d+1 := by
    simpa only [F,←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_pow,←Nat.cast_one (R:=ℤ),←Nat.cast_add,
        Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv
  have lower := sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=2) (by omega) (by decide)
  obtain ⟨p,pp,pf⟩ := Nat.exists_prime_and_dvd (n:=F.natAbs) (by change 1<F.natAbs at lower; omega)
  have seed := pf.trans (fs.trans (odd_divisor_seed hu hd))
  have p2 : p≠2 := by
    rintro rfl
    have two := dvd_pow_self 2 up.ne'
    omega
  have pnd : ¬p∣2*d := by
    intro bad
    rcases pp.dvd_mul.mp bad with a|a
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp a)
    · exact pp.not_dvd_one (exponent_coprime hu sq ▸ Nat.dvd_gcd (a.trans hd) seed)
  let : Fact p.Prime := ⟨pp⟩
  let : NeZero ((2*d:ℕ):ZMod p) := ⟨fun eq => pnd ((ZMod.natCast_eq_zero_iff _ _).mp eq)⟩
  have root : (cyclotomic (2*d) (ZMod p)).IsRoot ((2:ℕ):ZMod p) := by
    simpa only [map_cyclotomic_int] using root_of_eval_prime (b:=2) (cyclotomic (2*d) ℤ) pf
  exact ⟨p,pp,p2,seed,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

theorem seeds_for_base {b u : ℕ} (hu : Odd u) (sq : Squarefree (b^u+1))
    (valid : b=2 ∨ 4≤b) : PrimitiveSeeds b u := by
  rcases valid with rfl|hi
  · exact binary_primitive hu sq
  · exact primitive_seeds hi hu sq

private theorem lift_square {M : Type*} [Monoid M] {x : M} {k : ℕ}
    (ho : orderOf (x^2)=2*k) : orderOf x=2*(2*k) := by
  have dv := orderOf_pow_dvd (x:=x) 2
  rw [ho] at dv
  have even := (dvd_mul_right 2 k).trans dv
  have eq := orderOf_pow_of_dvd (x:=x) (by decide : (2:ℕ)≠0) even
  rw [ho] at eq
  omega

theorem lift_order {M : Type*} [Monoid M] (x : M) (r d : ℕ)
    (ho : orderOf (x^(2^r))=2*d) : orderOf x=2^(r+1)*d := by
  induction r generalizing x with
  | zero => simpa using ho
  | succ r ih =>
    have parent : orderOf ((x^2)^(2^r))=2*d := by
      rwa [←pow_mul,Nat.mul_comm 2 (2^r),←pow_succ]
    have lifted := ih (x^2) parent
    have mul : 2^(r+1)*d=2*(2^r*d) := by rw [pow_succ]; ring
    rw [mul] at lifted
    rw [lift_square lifted,pow_succ (2:ℕ) (r+1),mul_comm (2^(r+1)) 2,mul_assoc,mul]

/-- Order in the original base after separating the odd part of the exponent. -/
theorem binomial_orders {b r u : ℕ} (hu : Odd u) (sq : Squarefree (b^(2^r*u)+1))
    (base : b^(2^r)=2 ∨ 4≤b^(2^r)) :
    ∀ d, d∣u → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^(2^r*u)+1 ∧ orderOf (b:ZMod p)=2^(r+1)*d := by
  rw [pow_mul] at sq ⊢
  intro d hd
  obtain ⟨p,pp,p2,s,ord⟩ := seeds_for_base hu sq base d hd
  push_cast at ord
  exact ⟨p,pp,p2,s,lift_order _ _ _ ord⟩

#print axioms binary_primitive
#print axioms binomial_orders
end EvenFiveOrders
