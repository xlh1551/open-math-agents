import EvenFiveSecondGeneration
import EvenFiveCheckData
namespace EvenFiveSource

private theorem sourcePrime {p : ℕ} (mem : p∈sourcePrimes) : p.Prime := by
  simp only [sourcePrimes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

/-- A second period must contain every prime factor detected in a first
period by a failed power test. -/
private theorem force_prime {M : Type*} [Monoid M] {x : M} {l d k : ℕ}
    (lp : l.Prime) (ld : l∣d) (period : x^d=1) (short : x^(d/l)≠1)
    (other : x^k=1) : l∣k := by
  have lo : l∣orderOf x := by
    by_contra no
    have co := (lp.coprime_iff_not_dvd.mpr no).symm
    have dv := orderOf_dvd_of_pow_eq_one period
    have eq := Nat.mul_div_cancel' ld
    have part : orderOf x∣(d/l)*l := by simpa only [Nat.mul_comm (d/l) l,eq] using dv
    exact short (orderOf_dvd_iff_pow_eq_one.mp (co.dvd_of_dvd_mul_right part))
  exact lo.trans (orderOf_dvd_of_pow_eq_one other)

private theorem odd_power {k q : ℕ} (odd : Odd k) :
    (-2:ZMod q)^k=1 ↔ q∣2^k+1 := by
  rw [odd.neg_pow,←ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro eq <;> linear_combination -eq

private theorem ordinary_power {k l : ℕ} : (2:ZMod l)^k=1 ↔ l∣2^k-1 := by
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (show 1≤2^k from Nat.two_pow_pos k)]
  push_cast
  exact sub_eq_zero.symm

theorem SourceCheck.excludes {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime)
    (qp : q.Prime) (qr : q%120=19) (qd : q∣(2^(2^((padicValNat 2 n).factorization 2))+1)+1)
    (c : SourceCheck) (valid : c.valid q=true) : False := by
  let r := (padicValNat 2 n).factorization 2
  let k := 2^r-1
  have oddr := Nat.not_even_iff_odd.mp (fun ev => (EvenFiveCompanion.prime_index_filter h hs four fp).1 (even_iff_two_dvd.mp ev))
  have rp : r≠0 := by have := Nat.odd_iff.mp (show Odd r from oddr); omega
  have pos := Nat.two_pow_pos r
  have ko := Nat.odd_iff.mpr (show k%2=1 by dsimp [k]; have := dvd_pow_self 2 rp; omega)
  have eq : (2^(2^r)+1)+1=2*(2^k+1) := by
    dsimp [k]
    conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
    ring
  have base : q∣2^k+1 := (qp.dvd_mul.mp (eq ▸ qd)).resolve_left (fun dv => by
    have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp dv; omega)
  by_cases l0 : c.l=0
  · simp only [SourceCheck.valid,if_pos l0,decide_eq_true_eq] at valid
    exact ((Nat.dvd_prime qp).mp valid.2.2).elim (by omega) (by omega)
  simp only [SourceCheck.valid,if_neg l0,decide_eq_true_eq] at valid
  obtain ⟨db,jb,lp,od,ld,pow,short,tail⟩ := valid
  have reduce (a m : ℕ) (small : a<65536) : m∣twoResidue 16 a m+1 ↔ m∣2^a+1 := by
    rw [twoResidue_eq (show a<2^16 from small)]
    exact ((Nat.mod_modEq _ _).add_right 1).dvd_iff (dvd_refl m)
  rw [reduce _ _ db] at pow
  rw [reduce _ _ ((Nat.div_le_self ..).trans_lt db)] at short
  have od' := Nat.odd_iff.mpr od
  have cutOdd := od'.of_dvd_nat (Nat.div_dvd_of_dvd ld)
  have lk : c.l∣k := force_prime (sourcePrime lp) ld ((odd_power od').mpr pow)
    (fun hit => short ((odd_power cutOdd).mp hit)) ((odd_power ko).mpr base)
  by_cases b0 : c.b=0
  · rw [if_pos b0] at tail
    exact tail (mersenne_divisors h hs four fp lk)
  rw [if_neg b0] at tail
  obtain ⟨bp,mem,bj,full,shorter⟩ := tail
  have reduceOne (a m : ℕ) (small : a<65536) : twoResidue 16 a m=1%m ↔ m∣2^a-1 := by
    rw [twoResidue_eq (show a<2^16 from small),eq_comm]
    exact Nat.modEq_iff_dvd' (Nat.two_pow_pos _)
  rw [reduceOne _ _ jb] at full
  have shortDiv : ¬c.l∣2^(c.j/c.b)-1 := fun hit => shorter ((reduceOne (c.j/c.b) c.l ((Nat.div_le_self ..).trans_lt jb)).mpr hit)
  have br : c.b∣r := force_prime (sourcePrime bp) bj (ordinary_power.mpr full) (fun hit => shortDiv (ordinary_power.mp hit)) (ordinary_power.mpr lk)
  by_cases five : c.b=5
  · exact index_not_five h hs four fp (five ▸ br)
  have bm : c.b∈EvenFiveCompanion.blockedIndices := by
    simp only [EvenFiveCompanion.blockedIndices,Finset.mem_insert,Finset.mem_singleton] at mem ⊢
    tauto
  exact EvenFiveCompanion.composite_core h hs four bm br fp

#print axioms SourceCheck.excludes
end EvenFiveSource
