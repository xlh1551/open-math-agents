import EvenFiveExponentBudget
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
open Polynomial
namespace FermatSquarefree

/-- The positive cyclotomic factor carrying order exactly 2d when the seed is squarefree. -/
noncomputable def block (d : ℕ) : ℕ := ((cyclotomic (2*d) ℤ).eval 2).natAbs

theorem block_cast (d m : ℕ) : (block d : ZMod m)=(cyclotomic (2*d) (ZMod m)).eval 2 := by
  have pos := cyclotomic_pos' (2*d) (by decide : (1:ℤ)<2)
  have e := eval_intCast_map (Int.castRingHom (ZMod m)) (cyclotomic (2*d) ℤ) (2:ℤ)
  dsimp [block]
  rw [←Int.cast_natCast (R:=ZMod m),Int.natAbs_of_nonneg pos.le]
  simpa [map_cyclotomic_int] using e.symm

/-- For squarefree odd d the cyclotomic value is always 3 modulo eight. -/
theorem block_mod_eight (d : ℕ) (od : Odd d) (sf : Squarefree d) : block d%8=3 := by
  suffices hh : (cyclotomic (2*d) (ZMod 8)).eval 2=3 by
    rw [←block_cast] at hh
    exact (ZMod.natCast_eq_natCast_iff' (block d) 3 8).mp (by simpa using hh)
  induction d using induction_on_primes with
  | zero => exact (by simpa using od : False).elim
  | one => norm_num [cyclotomic_two]
  | prime_mul p a pp ih =>
    obtain ⟨co,_,sa⟩ := Nat.squarefree_mul_iff.mp sf
    have oa := od.of_dvd_nat (dvd_mul_left a p)
    have op := od.of_dvd_nat (dvd_mul_right p a)
    have p2 : p≠2 := by rintro rfl; exact (by decide : ¬Odd 2) op
    have nd : ¬p∣2*a := by
      intro hd
      rcases pp.dvd_mul.mp hd with u|u
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp u)
      · exact (pp.coprime_iff_not_dvd.mp co) u
    have eq := congrArg (fun f : (ZMod 8)[X] => f.eval 2) (cyclotomic_expand_eq_cyclotomic_mul pp nd (ZMod 8))
    simp only [expand_eval,eval_mul] at eq
    have zero : (2:ZMod 8)^p=0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3≤p by have := pp.two_le; omega)
      rw [hk,pow_add,show (2:ZMod 8)^3=0 by decide,zero_mul]
    have apos := sa.ne_zero
    rw [zero,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (show 1<2*a by omega),ih oa sa] at eq
    rw [show 2*(p*a)=2*a*p by ring]
    calc (cyclotomic (2*a*p) (ZMod 8)).eval 2
          = (cyclotomic (2*a*p) (ZMod 8)).eval 2*(3*3) := by rw [show (3:ZMod 8)*3=1 by decide,mul_one]
        _ = 3 := by rw [←mul_assoc,←eq,one_mul]

theorem block_dvd {d : ℕ} (dp : 0<d) : block d∣2^d+1 := by
  have proper : d∈(2*d).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩
  have pol := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  have val := eval_dvd (x:=(2:ℤ)) pol
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at val
  have id : (2:ℤ)^(2*d)-1=(2^d-1)*(2^d+1) := by rw [Nat.mul_comm 2 d,pow_mul]; ring
  rw [id] at val
  have gt : 1<(2:ℤ)^d := one_lt_pow₀ (by decide) dp.ne'
  have dv := (mul_dvd_mul_iff_left (sub_ne_zero.mpr gt.ne')).mp val
  simpa only [block,←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_pow,←Nat.cast_one (R:=ℤ),
    ←Nat.cast_add,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv

theorem block_order {q d D : ℕ} (qp : q.Prime) (qb : q∣block d) (dd : d∣D)
    (ko : Odd D) (sq : Squarefree (2^D+1)) : orderOf (2:ZMod q)=2*d := by
  have do' := ko.of_dvd_nat dd
  have dp : 0<d := by obtain ⟨k,hk⟩ := do'; omega
  have dn := (block_dvd dp).trans (OddFiveSeeds.odd_divisor_seed (b:=2) ko dd)
  have qr := qb.trans dn
  have q2 : q≠2 := by
    rintro rfl
    have z := dvd_pow_self 2 (show D≠0 by obtain ⟨k,hk⟩ := ko; omega)
    omega
  have ndiv : ¬q∣2*d := by
    intro bad
    rcases qp.dvd_mul.mp bad with a|a
    · exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp a)
    · exact qp.not_dvd_one (OddFiveSeeds.exponent_coprime ko sq ▸ Nat.dvd_gcd (a.trans dd) qr)
  let : Fact q.Prime := ⟨qp⟩
  let : NeZero ((2*d:ℕ):ZMod q) := ⟨fun eq => ndiv ((ZMod.natCast_eq_zero_iff _ _).mp eq)⟩
  have root : (cyclotomic (2*d) (ZMod q)).IsRoot ((2:ℕ):ZMod q) := by
    simpa only [map_cyclotomic_int] using OddFiveSeeds.root_of_eval_prime (b:=2) (cyclotomic (2*d) ℤ) qb
  exact (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm

#print axioms block_mod_eight
#print axioms block_order
end FermatSquarefree
