import FiveNoFiveElevenOddIndices
namespace FiveNoFive
open Finset
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private def stripExponent (q : ℕ) : ℕ :=
  (q-1)/Nat.gcd (q-1) (excludedElevenIndices.prod^17)

private def elevenRow (q : ℕ) : Bool :=
  (q==61) || (q==73453) || (FermatIndexClosure.power (q*121-121) 18 (stripExponent q) q != 1)

private theorem allElevenRows : broadKeep.all elevenRow=true := by decide +kernel

private theorem odd_half_power {n u q : ℕ} (od : Odd u) (eq : n.factorization 11=2*u)
    (hit : q∣1+11^n.factorization 11) : (-121:ZMod q)^u=1 := by
  have cast := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  rw [eq,pow_mul] at cast
  push_cast at cast
  rw [od.neg_pow]
  linear_combination -cast

theorem eleven_small_candidates {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (qp : q.Prime) (q2 : q≠2)
    (cut : q≤131071) (hit : q∣1+11^n.factorization 11) :
    q=61 ∨ q=73453 := by
  have wm : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have nf : ¬4∣n.factorization 11 := fun h => (Nat.not_lt_of_ge cut)
    (high_repeat_factor D big h13 wm (repeat_multiple D h13 wm (Or.inr h)) qp q2 hit)
  have shape : S={11,17,19,53,79} := D.shape.resolve_left (fun s => nf
    (dvd_trans (by decide : 4∣2048) (exp11_2048_of_41 D s big h13)))
  let u := n.factorization 11/2
  have ev := all_repeated_even D wm
  have eq : n.factorization 11=2*u := by dsimp[u];omega
  have od : Odd u := Nat.odd_iff.mpr (by omega)
  have co := eleven_odd_indices D big h13 od eq
  have zn := to_n qp q2 (hit.trans (shift D (mem_of_repeated D wm)))
  have ns := fun qs => repeated_misses_support D (Or.inl h13) wm qs hit
  have oq : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,zn,D.perfect.2.ne'⟩,q2,ns⟩
  have sm : q∈small (ordinary n S) 131071 := mem_filter.mpr ⟨oq,cut⟩
  have row := List.all_eq_true.mp allElevenRows q (List.mem_toFinset.mp (broad_cover D (shape.trans (by decide)) big h13 sm))
  let : Fact q.Prime := ⟨qp⟩
  let d := orderOf (-121:ZMod q)
  have pp := odd_half_power od eq hit
  have du : d∣u := orderOf_dvd_of_pow_eq_one pp
  let g := Nat.gcd (q-1) (excludedElevenIndices.prod^17)
  have gd : g∣excludedElevenIndices.prod^17 := Nat.gcd_dvd_right (q-1) _
  have cg : Nat.Coprime d g := ((co.pow_right 17).of_dvd_left du).of_dvd_right gd
  have nz : (-121:ZMod q)≠0 := by
    intro bad
    have un : u≠0 := fun h => (by decide : ¬Odd 0) (h ▸ od)
    rw [bad,zero_pow un] at pp
    exact zero_ne_one pp
  have period : d∣q-1 := ZMod.orderOf_dvd_card_sub_one nz
  have ex : (q-1)/g*g=q-1 := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have period2 : d∣(q-1)/g*g := by rw [ex]; exact period
  have ds : d∣stripExponent q := cg.dvd_of_dvd_mul_right period2
  have powOne := orderOf_dvd_iff_pow_eq_one.mp (show orderOf (-121:ZMod q)∣stripExponent q from ds)
  have baseCast : ((q*121-121:ℕ):ZMod q)=-121 := by
    rw [Nat.cast_sub (by have := qp.two_le;omega),Nat.cast_mul,ZMod.natCast_self]
    norm_num
  have key : (q*121-121)^(stripExponent q)%q=1 := by
    have k := (ZMod.natCast_eq_natCast_iff' ((q*121-121)^stripExponent q) 1 q).mp (by rw [Nat.cast_pow,baseCast];simpa using powOne)
    simpa only [Nat.mod_eq_of_lt qp.one_lt] using k
  have small : stripExponent q<2^18 := by
    have z := Nat.div_le_self (q-1) g
    change (q-1)/g < 2^18
    exact lt_of_le_of_lt z (by omega)
  have verified := FermatIndexClosure.power_eq (a:=q*121-121) (m:=q) small
  simpa only [elevenRow,verified,key,show ((1:ℕ) != 1)=false by decide,Bool.or_false,Bool.or_eq_true,beq_iff_eq] using row

theorem eleven_73453_period {n u : ℕ} (od : Odd u) (eq : n.factorization 11=2*u) :
    73453∣1+11^n.factorization 11 ↔ 6121∣u := by
  have cert : 73453∣11^(2*6121)+1 := power_div (fuel:=14) (by decide) (by decide) (by decide +kernel)
  have full : orderOf (-121:ZMod 73453)=6121 := by
    have cast := (ZMod.natCast_eq_zero_iff _ _).mpr cert
    rw [pow_mul] at cast
    push_cast at cast
    change (121:ZMod 73453)^6121+1=0 at cast
    have endpoint : (-121:ZMod 73453)^6121=1 := by
      rw [(by decide : Odd 6121).neg_pow]
      linear_combination -cast
    have dv := orderOf_dvd_of_pow_eq_one endpoint
    exact ((Nat.dvd_prime (by norm_num1 : Nat.Prime 6121)).mp dv).resolve_left
      (fun h => (by decide : (-121:ZMod 73453)≠1) (orderOf_eq_one_iff.mp h))
  constructor
  · intro hit
    simpa only [full] using orderOf_dvd_of_pow_eq_one (odd_half_power od eq hit)
  · intro dv
    simpa only [eq,pow_mul,Nat.add_comm 1] using cert.trans
      (by simpa only [pow_mul] using OddFiveSeeds.odd_divisor_seed (b:=11^2) od dv)

end FiveNoFive
#print axioms FiveNoFive.eleven_small_candidates
#print axioms FiveNoFive.eleven_73453_period
