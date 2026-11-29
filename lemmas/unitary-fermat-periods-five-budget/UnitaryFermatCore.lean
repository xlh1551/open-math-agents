import UnitaryLowValuation
/-! The unique odd prime which repeats to an odd exponent and is two modulo three
must divide the Fermat number selected by the two-adic valuation of v₂(n).
The balance and prime-source lemmas used here are due to @adammcarter. -/
namespace UnitaryFermatCore
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem core_forces {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz2 : z ≠ 2) (hc : z%3=2) (he : Odd e) (hm : 0 < m)
    (E : (2^m+1)*(1+z^e)*∏ p ∈ P,(p+1) = 2^(m+1)*z^e*∏ p ∈ P,p) :
    Even m ∧ z ∣ 2^(2^(m.factorization 2))+1 ∧ z ≠ 17 ∧ z ≠ 257 ∧ z ≠ 641 := by
  let F := 2^(2^(m.factorization 2))+1
  have hK := prime_dvd_prime_pow (e:=e) hz
  have nz {p : ℕ} (hh : p ≠ z) : p ∉ ({z}:Finset ℕ) := by simpa using hh
  obtain ⟨s1,s2,_,_,_,_,s7,s8⟩ := facts hP hK E
  have hz1 : z+1 ∣ 1+z^e := by simpa [Nat.add_comm] using he.nat_add_dvd_pow_add_pow z 1
  have hz3 : 3 ∣ 1+z^e := (show 3 ∣ z+1 by omega).trans hz1
  have no9 : ¬9 ∣ (2^m+1)*(1+z^e)*∏ p ∈ P,(p+1) :=
    S_sq hP hK E Nat.prime_three (by decide) (nz (by omega))
  have ban {p : ℕ} (hp : p ∈ P) : ¬3 ∣ p+1 :=
    s8 3 Nat.prime_three (by decide) (nz (by omega)) hz3 p hp
  have ev : Even m := by
    by_contra h
    have h3 := three_dvd_two_pow_add_one (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h))
    exact no9 ((Nat.mul_dvd_mul h3 hz3).mul_right _)
  have hm2 : 2 ∣ m := even_iff_two_dvd.mp ev
  have hr : 0 < m.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hm.ne' hm2
  have hde : 2 ∣ 2^(m.factorization 2) := dvd_pow_self _ hr.ne'
  obtain ⟨k,hk⟩ := hde
  have f3 : F%3=2 := by
    dsimp [F]
    rw [hk,pow_mul]
    have h4 := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
    simpa [one_pow,Nat.ModEq] using h4.add (Nat.ModEq.refl 1)
  obtain ⟨p,pp,pf,pc⟩ := exists_prime_mod3 F f3
  have fd : F ∣ 2^m+1 := by
    have odd : Odd (m / 2^(m.factorization 2)) :=
      Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two hm.ne' (even_iff_two_dvd.mp h))
    have hd := odd.nat_add_dvd_pow_add_pow (2^(2^(m.factorization 2))) 1
    rw [one_pow,← pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at hd
    exact hd
  have p2 : p ≠ 2 := by
    intro hp
    have hd := hp ▸ pf.trans fd
    have := dvd_pow_self 2 hm.ne'
    omega
  have pz : p=z := by
    by_contra hh
    exact ban (s2 p pp p2 (nz hh) (pf.trans fd)) (by omega)
  refine ⟨ev,pz ▸ pf,?_,?_,?_⟩
  · rintro rfl
    exact no9 (((show 9 ∣ 17+1 by decide).trans hz1).mul_left _ |>.mul_right _)
  · rintro rfl
    have p43 := s7 43 (by decide) (by decide) (nz (by decide)) ((show 43 ∣ 257+1 by decide).trans hz1)
    have p11 := s1 11 (by decide) (by decide) (nz (by decide)) 43 p43 (by decide)
    exact ban p11 (by decide)
  · rintro rfl
    have p107 := s7 107 (by decide) (by decide) (nz (by decide)) ((show 107 ∣ 641+1 by decide).trans hz1)
    exact ban p107 (by decide)

theorem fermat_core {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) (hc : z%3=2) (he : Odd (n.factorization z)) :
    Even (padicValNat 2 n) ∧ z ∣ 2^(2^((padicValNat 2 n).factorization 2))+1 ∧
      z ≠ 17 ∧ z ≠ 257 ∧ z ≠ 641 := by
  obtain ⟨hd,simple⟩ := simple_of_unique_repeated h.2.ne' hs
  have z2 := ((hs z).mpr rfl).2.1
  obtain ⟨hp,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hd,h.2.ne'⟩) z2 simple
  have two := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  simpa only [Nat.factorization_def n Nat.prime_two] using core_forces hp hz z2 hc he two E

/-- If r < 2100 divides a Fermat number then its multiplicative order divides 2048. -/
private theorem bounded_order {z s : ℕ} (hz : z.Prime) (z2 : z ≠ 2) (small : z<2100)
    (hd : z ∣ 2^(2^s)+1) : 2^2048 % z = 1 := by
  letI : Fact z.Prime := ⟨hz⟩
  have twon : (2 : ZMod z) ≠ 0 := by
    intro hh
    have h := (ZMod.natCast_eq_zero_iff 2 z).mp hh
    exact z2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h)
  have neg := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at neg
  have powone : (2 : ZMod z)^(2^(s+1)) = 1 := by
    rw [pow_succ,pow_mul]
    have hn : (2 : ZMod z)^(2^s) = -1 := by linear_combination neg
    rw [hn]; ring
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one powone)
  have hfermat : (2 : ZMod z)^(z-1) = 1 := by
    have hh := congrArg (fun v : (ZMod z)ˣ => (v : ZMod z)) (pow_card_eq_one (x:=Units.mk0 2 twon))
    simpa [ZMod.card_units_eq_totient,Nat.totient_prime hz] using hh
  have bound := Nat.le_of_dvd (by have := hz.two_le; omega : 0<z-1) (orderOf_dvd_of_pow_eq_one hfermat)
  rw [hj] at bound
  have jl : j ≤ 11 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 12≤j by omega)
    omega
  have dv : orderOf (2 : ZMod z) ∣ 2048 := hj ▸ pow_dvd_pow 2 jl
  have result := orderOf_dvd_iff_pow_eq_one.mp dv
  have eq : ((2^2048 : ℕ) : ZMod z) = ((1 : ℕ) : ZMod z) := by push_cast; exact result
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hz.one_lt] using hmod

private theorem table : ∀ q : Fin 2100, q.val%6=5 → 2^2048 % q.val = 1 →
    q.val=5 ∨ q.val=17 ∨ q.val=257 ∨ q.val=641 := by decide +kernel

theorem fermat_factor_below {z s : ℕ} (hz : z.Prime) (z2 : z ≠ 2) (hc : z%3=2)
    (small : z<2100) (hd : z ∣ 2^(2^s)+1) : z=5 ∨ z=17 ∨ z=257 ∨ z=641 := by
  have ho := Nat.odd_iff.mp (hz.odd_of_ne_two z2)
  exact table ⟨z,small⟩ (by change z%6=5; omega) (bounded_order hz z2 small hd)

theorem below_2100 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) (hc : z%3=2) (he : Odd (n.factorization z))
    (small : z<2100) : z=5 := by
  obtain ⟨_,hd,a,b,c⟩ := fermat_core h hz hs hc he
  have z2 := ((hs z).mpr rfl).2.1
  have odd := Nat.odd_iff.mp (hz.odd_of_ne_two z2)
  have hits := table ⟨z,small⟩ (by change z%6=5; omega) (bounded_order hz z2 small hd)
  simpa [a,b,c] using hits

#print axioms fermat_core
#print axioms below_2100
end UnitaryFermatCore
