import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Multiplicity

namespace FermatSuccessor

/-- If s=2·5^a−1 is prime, the order of two at s divides four times an odd number. -/
theorem twice_five_period {s a : ℕ} (sp : s.Prime) (pure : s+1=2*5^a) :
    ∃ L : ℕ, Odd L ∧ (2:ZMod s)^(4*L)=1 := by
  have ap : 0<a := by by_contra! no; rw [Nat.eq_zero_of_le_zero no,pow_zero] at pure; have := sp.two_le; omega
  have five := dvd_pow_self 5 ap.ne'
  have s5 : s%5=4 := by omega
  have ge : 5≤5^a := Nat.le_self_pow ap.ne' _
  have s2 : s≠2 := by omega
  have ev : Even a := by
    by_contra no
    obtain ⟨k,ak⟩ := Nat.not_even_iff_odd.mp no
    have z := ((show 5^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 5
    rw [ak,show 2*k+1=2*k+1 by rfl,pow_succ,pow_mul] at pure
    simp only [one_pow,one_mul,Nat.ModEq] at z
    have eq : 3∣s := by omega
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three sp).mp eq
    omega
  have apow := padicValNat.pow_two_sub_one (by decide : 1<5) (by decide : ¬2∣5) ap.ne' ev
  have v6 : padicValNat 2 (5+1)=1 := by
    change padicValNat 2 6=1
    have lo := (padicValNat_dvd_iff_le (p:=2) (a:=6) (n:=1) (by decide)).mp (by decide)
    have hi := mt (padicValNat_dvd_iff_le (p:=2) (a:=6) (n:=2) (by decide)).mpr (by decide)
    omega
  have v4 : padicValNat 2 (5-1)=2 := by
    change padicValNat 2 4=2
    have lo := (padicValNat_dvd_iff_le (p:=2) (a:=4) (n:=2) (by decide)).mp (by decide)
    have hi := mt (padicValNat_dvd_iff_le (p:=2) (a:=4) (n:=3) (by decide)).mpr (by decide)
    omega
  rw [v6,v4] at apow
  let b := 5^a-1
  have bn : b≠0 := by dsimp [b]; omega
  have val : b.factorization 2 = a.factorization 2+2 := by
    rw [Nat.factorization_def _ Nat.prime_two,Nat.factorization_def _ Nat.prime_two]
    dsimp [b]; omega
  let L := ordCompl[2] b
  have odd := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two bn (even_iff_two_dvd.mp ev))
  have eq : 4*2^(a.factorization 2)*L=b := by
    have old := Nat.ordProj_mul_ordCompl_eq_self b 2
    change 2^(b.factorization 2)*L=b at old
    rw [val,pow_add,Nat.mul_comm _ (2^2)] at old
    exact old
  let : Fact s.Prime := ⟨sp⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have res : (s:ZMod 5)=4 := (ZMod.natCast_eq_natCast_iff' s 4 5).mpr s5
  have square : IsSquare (5:ZMod s) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=s) (by decide) s2).mp
    rw [res]; exact ⟨2,by decide⟩
  obtain ⟨u,hu⟩ := square
  have sminus : s-1=2*b := by dsimp [b]; omega
  have unit : (2:ZMod s)*5^a=1 := by
    have cast := congrArg (fun z : ℕ => (z:ZMod s)) pure
    push_cast at cast
    simpa using cast.symm
  have five_ne : (5:ZMod s)≠0 := by
    intro zero; rw [zero,zero_pow ap.ne',mul_zero] at unit; exact zero_ne_one unit
  have un : u≠0 := by intro z; rw [z,zero_mul] at hu; exact five_ne hu
  have order : (5:ZMod s)^b=1 := by
    rw [hu,←pow_two,←pow_mul,←sminus]
    exact ZMod.pow_card_sub_one_eq_one un
  have mult : b ∣ a*(4*L) := by
    obtain ⟨v,av⟩ := Nat.ordProj_dvd a 2
    change a=2^(a.factorization 2)*v at av
    refine ⟨v,?_⟩
    conv_lhs => lhs; rw [av]
    rw [←eq]; ring
  have gone : ((5:ZMod s)^a)^(4*L)=1 := by
    rw [←pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one order).trans mult)
  refine ⟨L,odd,?_⟩
  have poweq := congrArg (fun x : ZMod s => x^(4*L)) unit
  simpa only [mul_pow,gone,mul_one,one_pow] using poweq

/-- All exponents divisible by four miss every prime of the shape 2·5^a−1. -/
theorem no_pure_binary {s a m : ℕ} (sp : s.Prime) (pure : s+1=2*5^a) (four : 4∣m) :
    ¬s∣2^m+1 := by
  intro sd
  obtain ⟨L,odd,short⟩ := twice_five_period sp pure
  have s2 : s≠2 := by
    rintro rfl
    omega
  let : Fact s.Prime := ⟨sp⟩
  have bad : (2:ZMod s)^m = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr sd
  have ex := congrArg (fun x : ZMod s => x^L) bad
  rw [odd.neg_pow,one_pow,←pow_mul] at ex
  have good : (2:ZMod s)^(m*L)=1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one short).trans (mul_dvd_mul_right four L))
  have zero : ((2:ℕ):ZMod s)=0 := by push_cast; linear_combination ex-good
  exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero))

#print axioms twice_five_period
#print axioms no_pure_binary
end FermatSuccessor
