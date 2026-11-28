import UnitaryJointProfiles
open UnitaryCheckedBase
namespace UnitaryJoint
set_option maxHeartbeats 1200000
/-- Build the finite checker context from the multiplicative identity alone, the small-source
exclusion in note #191355, and the lower bound on the exponent. -/
theorem context_of_balance {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*26*(∏ p ∈ P, (p+1)) = 2^(m+1)*25*(∏ p ∈ P, p))
    (h5 : 5 ∉ P) (hm : 64 ≤ m) (large : ∀ p ∈ P, 3 ∣ p+1 → 1000000 ≤ p) : Ctx P m := by
  have notFive : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun hc he => hc (Finset.mem_singleton.mp he)
  have core : ∀ c : ℕ, c.Prime → c ∣ 25 → c ∈ ({5} : Finset ℕ) := by
    intro c hc hd
    have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow (show c ∣ 5^2 from hd))
    simpa using this
  obtain ⟨S1, -, S3, -, -, S6, -, S8⟩ := facts hP core E
  refine ⟨hP,E,fun c hc h2 h5 => S1 c hc h2 (notFive h5),
    fun c hc h2 h5 => S3 c hc h2 (notFive h5),fun c hc h2 h5 => S6 c hc h2 (notFive h5),
    S8 13 (by decide) (by decide) (notFive (by decide)) (by decide), ?_, large, hm⟩
  intro hd
  have hs := hd.trans (dvd_mul_left (∏ p ∈ P, (p+1)) ((2^m+1)*26))
  rw [E] at hs
  have h125 : 25 * 5 ∣ 25 * (2^(m+1) * ∏ p ∈ P, p) := by
    simpa only [show (5:ℕ)^3=25*5 by decide, mul_left_comm, mul_assoc, mul_comm] using hs
  have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<25) h125
  rcases Nat.prime_five.dvd_mul.mp h with h | h
  · exact (by decide : ¬5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
  · obtain ⟨p,hp,hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    exact h5 (((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp hpd) ▸ hp)

theorem five_spent {P : Finset ℕ} {m p : ℕ} (C : Ctx P m) (h19 : 19 ∈ P) (h79 : 79 ∈ P)
    (hp : p ∈ P) (hne19 : p≠19) (hne79 : p≠79) : ¬ 5 ∣ p+1 := by
  intro h5
  let X : List ℕ := [19,79]
  have hx : ∀ x ∈ X, x ∈ P := by
    intro x h
    simp only [X,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption
  have hsep : ∀ q ∈ ({p} : Finset ℕ), q ∉ X := by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    simpa [X] using And.intro hne19 hne79
  have hd := prod_mul_dvd hx (by decide) (T := {p}) (Finset.singleton_subset_iff.mpr hp) hsep
  rw [Finset.prod_singleton] at hd
  apply C.led
  have h125 := Nat.mul_dvd_mul h5 (by decide : 25 ∣ succProd X)
  exact h125.trans hd

/-- A compact summary of the 22 surviving lists. -/
theorem consequences {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h5 : 5 ∉ P) (h : ∀ p ∈ ([3,7,13,19,79] : List ℕ), p ∈ P) :
    31 ∈ P ∧ 37 ∈ P ∧ (61 ∈ P ∨ (73 ∈ P ∧ 127 ∈ P)) ∧
    9 ≤ (P.filter (· < 1025)).card ∧ (P.filter (· < 1025)).card ≤ 12 := by
  obtain ⟨L,hL,e⟩ := exact_profiles C h5 h
  have hall : ∀ X ∈ profiles, 31 ∈ X ∧ 37 ∈ X ∧
      (61 ∈ X ∨ (73 ∈ X ∧ 127 ∈ X)) ∧ 9 ≤ X.toFinset.card ∧ X.toFinset.card ≤ 12 := by decide +kernel
  obtain ⟨a,b,c,d,f⟩ := hall L hL
  have lift {p : ℕ} (hp : p ∈ L) : p ∈ P := by
    have := List.mem_toFinset.mpr hp
    rw [← e] at this
    exact (Finset.mem_filter.mp this).1
  refine ⟨lift a,lift b,?_,e ▸ d,e ▸ f⟩
  exact c.imp lift (fun ⟨i,j⟩ => ⟨lift i,lift j⟩)
#print axioms context_of_balance
#print axioms five_spent
#print axioms consequences
end UnitaryJoint
