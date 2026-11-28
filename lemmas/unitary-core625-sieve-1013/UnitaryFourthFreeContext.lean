import UnitaryFourthFreeChecker
import UnitaryLowValuation
namespace UnitaryFourthFree
set_option maxRecDepth 10000
open UnitaryCheckedBase (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem root_power {m d q : ℕ} (h : m%(2*d)=d) (hq : q ∣ 1+2^d) : q ∣ 2^m+1 := by
  simpa only [Nat.add_comm 1] using hq.trans (one_add_pow_dvd_of_odd_mul (z:=2) h)

theorem context {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (h5 : 5 ∉ P)
    (E : (2^m+1)*626*(∏ p ∈ P,(p+1)) = 2^(m+1)*625*(∏ p ∈ P,p))
    (hm : 128≤m) (mod4 : m%4=2) : Ctx P m := by
  have hn {c : ℕ} (hc : c≠5) : c ∉ ({5}:Finset ℕ) := by simpa using hc
  obtain ⟨s1,_,s3,s4,_,s6,_,s8⟩ := facts hP (hK5 4) E
  refine ⟨hP,E,fun c hc h2 h5 => s1 c hc h2 (hn h5),
    fun c hc h2 h5 => s3 c hc h2 (hn h5),fun c hc h2 h5 => s6 c hc h2 (hn h5),
    s8 313 (by decide) (by decide) (by decide) (by decide),?_,hm⟩
  intro hd
  have hD : 625*5 ∣ ((2^m+1)*(∏ p ∈ P,(p+1)))*626 :=
    ((Nat.mul_dvd_mul (five_dvd_two_pow_add_one mod4) hd).mul_right 626)
  have hD' : 625*5 ∣ (2^m+1)*626*(∏ p ∈ P,(p+1)) := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hD
  rw [E] at hD'
  have h125 : 625*5 ∣ 625*(2^(m+1)*(∏ p ∈ P,p)) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hD'
  have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<625) h125
  rcases Nat.prime_five.dvd_mul.mp h with h|h
  · exact (by decide : ¬5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
  · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    exact h5 (((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp hd) ▸ hp)

theorem initial {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : 79 ∈ P ∧ 157 ∈ P ∧ 313 ∈ P := by
  obtain ⟨_,_,_,_,_,_,s7,_⟩ := facts C.hP (hK5 4) C.E
  have c := s7 313 (by decide) (by decide) (by decide) (by decide)
  have d := C.s1 157 (by decide) (by decide) (by decide) 313 c (by decide)
  have e := C.s1 79 (by decide) (by decide) (by decide) 157 d (by decide)
  exact ⟨e,d,c⟩
end UnitaryFourthFree
