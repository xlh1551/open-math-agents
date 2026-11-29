import FiveNoFiveResult
namespace FiveNoFive

theorem smooth_residue_obstruction {n v : ℕ} {S : Finset ℕ} (D : Data n S)
    (cop : Nat.Coprime v (2*11*17*41*53)) (res : v%3=2) : ¬v∣2*n := by
  intro dv
  obtain ⟨q,qp,qv,qr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 v res
  have nc : ¬q∣(2*11*17*41*53) := fun qd => qp.not_dvd_one (cop ▸ Nat.dvd_gcd qv qd)
  have q2 : q≠2 := by rintro rfl;exact nc (by decide)
  have ns : q∉S := by
    intro qm
    rcases D.shape with eq|eq <;> rw [eq] at qm <;> simp only [Finset.mem_insert,Finset.mem_singleton] at qm
    all_goals rcases qm with rfl|rfl|rfl|rfl|rfl <;> first | exact nc (by decide) | contradiction
  exact bad_residue D qp q2 qr ns (to_n qp q2 (qv.trans dv))

theorem level_divisor {b j v : ℕ} (cop : Nat.Coprime v (2*11*17*41*53)) (res : v%3=2)
    (dv : v∣b^(2^j)+1) : BadLevel b j := by
  intro n S D bm u ou ex
  have lift := ou.nat_add_dvd_pow_add_pow (b^(2^j)) 1
  simp only [one_pow,←pow_mul,←ex] at lift
  exact smooth_residue_obstruction D cop res ((dv.trans lift).trans (by simpa only [Nat.add_comm 1] using shift D (mem_of_repeated D bm)))

theorem extra17_8 : BadLevel 17 8 := level_divisor (v:=416420137483480695801857) (by decide +kernel) (by decide) (power_div (fuel:=9) (by decide) (by decide) (by decide +kernel))
theorem extra19_8 : BadLevel 19 8 := level_divisor (v:=295667201) (by decide +kernel) (by decide) (power_div (fuel:=9) (by decide) (by decide) (by decide +kernel))
theorem extra41_5 : BadLevel 41 5 := level_divisor (v:=31468795771145892353) (by decide +kernel) (by decide) (power_div (fuel:=6) (by decide) (by decide) (by decide +kernel))
theorem extra53_5 : BadLevel 53 5 := level_divisor (v:=3283525959862263846587393) (by decide +kernel) (by decide) (power_div (fuel:=6) (by decide) (by decide) (by decide +kernel))
theorem extra11_8 : BadLevel 11 8 := level_divisor (v:=15190529) (by decide +kernel) (by decide) (power_div (fuel:=9) (by decide) (by decide) (by decide +kernel))
theorem extra19_9 : BadLevel 19 9 := level_divisor (v:=2191178753) (by decide +kernel) (by decide) (power_div (fuel:=10) (by decide) (by decide) (by decide +kernel))
theorem extra79_9 : BadLevel 79 9 := level_divisor (v:=3259445249) (by decide +kernel) (by decide) (power_div (fuel:=10) (by decide) (by decide) (by decide +kernel))

theorem exp19_4096 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 19∈S) : 4096∣n.factorization 19 := by
  have d8 := exp19 D pm
  have d9 : 512∣n.factorization 19 := by
    by_contra no
    exact extra19_8 D pm (n.factorization 19/256) (Nat.odd_iff.mpr (by omega)) (by omega)
  have d10 : 1024∣n.factorization 19 := by
    by_contra no
    exact extra19_9 D pm (n.factorization 19/512) (Nat.odd_iff.mpr (by omega)) (by omega)
  have d11 : 2048∣n.factorization 19 := by
    by_contra no
    exact level19_10 D pm (n.factorization 19/1024) (Nat.odd_iff.mpr (by omega)) (by omega)
  have d12 : 4096∣n.factorization 19 := by
    by_contra no
    exact level19_11 D pm (n.factorization 19/2048) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact d12
end FiveNoFive
