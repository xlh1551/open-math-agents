import UnitaryFourthTrees
import UnitaryLowValuation
namespace UnitaryFourth
set_option maxRecDepth 10000
open UnitaryCheckedBase (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem root_power {m d q : ℕ} (h : m%(2*d)=d) (hq : q ∣ 1+2^d) : q ∣ 2^m+1 := by
  simpa only [Nat.add_comm 1] using hq.trans (one_add_pow_dvd_of_odd_mul (z:=2) h)

theorem context {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (h5 : 5 ∉ P)
    (E : (2^m+1)*626*(∏ p ∈ P,(p+1)) = 2^(m+1)*625*(∏ p ∈ P,p))
    (hm : 128≤m) (mod4 : m%4=2) (hthree : 3∣m) : Ctx P m := by
  have hn {c : ℕ} (hc : c≠5) : c ∉ ({5}:Finset ℕ) := by simpa using hc
  have h13 := root_power (d:=6) (q:=13) (m:=m) (by omega) (by decide)
  obtain ⟨s1,_,s3,s4,_,s6,_,s8⟩ := facts hP (hK5 4) E
  refine ⟨hP,E,fun c hc h2 h5 => s1 c hc h2 (hn h5),
    fun c hc h2 h5 => s3 c hc h2 (hn h5),fun c hc h2 h5 => s6 c hc h2 (hn h5),
    s4 13 (by decide) (by decide) (by decide) h13,s8 313 (by decide) (by decide) (by decide) (by decide),?_,hm⟩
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

theorem initial {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h4 : m%4=2) (h3 : 3 ∣ m) :
    7 ∈ P ∧ 13 ∈ P ∧ 79 ∈ P ∧ 157 ∈ P ∧ 313 ∈ P := by
  obtain ⟨_,s2,_,_,_,_,s7,_⟩ := facts C.hP (hK5 4) C.E
  have a := s2 13 (by decide) (by decide) (by decide) (root_power (d:=6) (by omega) (by decide))
  have b := C.s1 7 (by decide) (by decide) (by decide) 13 a (by decide)
  have c := s7 313 (by decide) (by decide) (by decide) (by decide)
  have d := C.s1 157 (by decide) (by decide) (by decide) 313 c (by decide)
  have e := C.s1 79 (by decide) (by decide) (by decide) 157 d (by decide)
  exact ⟨b,a,e,d,c⟩

theorem forces_three {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (h4 : m%4=2) (h3 : 3∣m) : 3 ∈ P := by
  by_contra h
  apply three_kill C h5 h
  obtain ⟨a,b,c,d,e⟩ := initial C h4 h3
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem excludes_nine {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (h4 : m%4=2) : ¬ 9 ∣ m := by
  intro h9
  obtain ⟨h7,h13,h79,h157,h313⟩ := initial C h4 (by omega)
  obtain ⟨_,s2,_⟩ := facts C.hP (hK5 4) C.E
  have h37 := s2 37 (by decide) (by decide) (by decide) (root_power (d:=18) (by omega) (by decide))
  have h109 := s2 109 (by decide) (by decide) (by decide) (root_power (d:=18) (by omega) (by decide))
  have h11 := C.s1 11 (by decide) (by decide) (by decide) 109 h109 (by decide)
  have h19 := C.s1 19 (by decide) (by decide) (by decide) 37 h37 (by decide)
  have h3 := C.s1 3 (by decide) (by decide) (by decide) 11 h11 (by decide)
  apply wall_kill C h5
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem fourth_prime_restrictions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (hm : 128≤padicValNat 2 n) (h4 : padicValNat 2 n % 4=2) :
    (3 ∣ padicValNat 2 n → 3 ∣ n) ∧ ¬9 ∣ padicValNat 2 n := by
  obtain ⟨hp,h5,E⟩ := setup h hs
  rw [he] at E
  constructor
  · intro h3
    have C := context hp h5 E hm h4 h3
    have ha := forces_three C h5 h4 h3
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
  · intro h9
    exact excludes_nine (context hp h5 E hm h4 (by omega)) h5 h4 h9
#print axioms forces_three
#print axioms excludes_nine
#print axioms fourth_prime_restrictions
end UnitaryFourth
