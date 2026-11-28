import UnitaryBridgeParent
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem two_pow_mul_pow_of_odd_primes_eq {M z : ℕ} (hM : M ≠ 0)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = z) : ∃ k j, M = 2 ^ k * z ^ j := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hu0 : M / 2 ^ M.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hM).ne'
  have hodd : ¬ 2 ∣ M / 2 ^ M.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hM
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := z) hu0 (fun {d} hd hdd =>
    h d hd (fun h2 => hodd (h2 ▸ hdd)) (hdd.trans (Nat.ordCompl_dvd M 2)))
  exact ⟨M.factorization 2, _, by rw [← hu]; exact hmul.symm⟩

theorem three_dvd_two_pow_add_one {m : ℕ} (hm : m % 2 = 1) : 3 ∣ 2 ^ m + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr hm)
  rwa [one_pow] at h

theorem five_dvd_two_pow_add_one {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 4 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem prime_dvd_prime_pow {z e : ℕ} (hz : z.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
  fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp
    (hc.dvd_of_dvd_pow hd))

theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd

theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem prime_611065913 : Nat.Prime 611065913 := by
  refine lucas_primality 611065913 (3 : ZMod 611065913) ?_ (fun q hq hd => ?_)
  · rw [show 611065913 - 1 = 611065912 from by norm_num]
    reduce_mod_char
  · have e : 611065913 - 1 = [2 ^ 3, 1013 ^ 1, 75403 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 2 = 305532956 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 305532956 = ((611065912 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 1013 = 603224 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 603224 = ((340408484 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 75403 = 8104 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 8104 = ((306963438 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_825753601 : Nat.Prime 825753601 := by
  refine lucas_primality 825753601 (23 : ZMod 825753601) ?_ (fun q hq hd => ?_)
  · rw [show 825753601 - 1 = 825753600 from by norm_num]
    reduce_mod_char
  · have e : 825753601 - 1 = [2 ^ 19, 3 ^ 2, 5 ^ 2, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 2 = 412876800 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 412876800 = ((825753600 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 3 = 275251200 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 275251200 = ((769286199 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 5 = 165150720 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 165150720 = ((50952529 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 7 = 117964800 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 117964800 = ((709772069 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1389171559 : Nat.Prime 1389171559 := by
  refine lucas_primality 1389171559 (3 : ZMod 1389171559) ?_ (fun q hq hd => ?_)
  · rw [show 1389171559 - 1 = 1389171558 from by norm_num]
    reduce_mod_char
  · have e : 1389171559 - 1 = [2 ^ 1, 3 ^ 1, 17 ^ 2, 801137 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1389171559 - 1) / 2 = 694585779 from by norm_num]
      have h2 : (3 : ZMod 1389171559) ^ 694585779 = ((1389171558 : ℕ) : ZMod 1389171559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1389171559 - 1) / 3 = 463057186 from by norm_num]
      have h2 : (3 : ZMod 1389171559) ^ 463057186 = ((667583411 : ℕ) : ZMod 1389171559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1389171559 - 1) / 17 = 81715974 from by norm_num]
      have h2 : (3 : ZMod 1389171559) ^ 81715974 = ((745221501 : ℕ) : ZMod 1389171559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1389171559 - 1) / 801137 = 1734 from by norm_num]
      have h2 : (3 : ZMod 1389171559) ^ 1734 = ((893295967 : ℕ) : ZMod 1389171559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]
    reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]
    reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_70525124609 : Nat.Prime 70525124609 := by
  refine lucas_primality 70525124609 (3 : ZMod 70525124609) ?_ (fun q hq hd => ?_)
  · rw [show 70525124609 - 1 = 70525124608 from by norm_num]
    reduce_mod_char
  · have e : 70525124609 - 1 = [2 ^ 21, 33629 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70525124609 - 1) / 2 = 35262562304 from by norm_num]
      have h2 : (3 : ZMod 70525124609) ^ 35262562304 = ((70525124608 : ℕ) : ZMod 70525124609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70525124609 - 1) / 33629 = 2097152 from by norm_num]
      have h2 : (3 : ZMod 70525124609) ^ 2097152 = ((41758406289 : ℕ) : ZMod 70525124609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_161682554881 : Nat.Prime 161682554881 := by
  refine lucas_primality 161682554881 (31 : ZMod 161682554881) ?_ (fun q hq hd => ?_)
  · rw [show 161682554881 - 1 = 161682554880 from by norm_num]
    reduce_mod_char
  · have e : 161682554881 - 1 = [2 ^ 19, 3 ^ 2, 5 ^ 1, 7 ^ 1, 11 ^ 1, 89 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (161682554881 - 1) / 2 = 80841277440 from by norm_num]
      have h2 : (31 : ZMod 161682554881) ^ 80841277440 = ((161682554880 : ℕ) : ZMod 161682554881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (161682554881 - 1) / 3 = 53894184960 from by norm_num]
      have h2 : (31 : ZMod 161682554881) ^ 53894184960 = ((51317120649 : ℕ) : ZMod 161682554881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (161682554881 - 1) / 5 = 32336510976 from by norm_num]
      have h2 : (31 : ZMod 161682554881) ^ 32336510976 = ((90856096301 : ℕ) : ZMod 161682554881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (161682554881 - 1) / 7 = 23097507840 from by norm_num]
      have h2 : (31 : ZMod 161682554881) ^ 23097507840 = ((5645139987 : ℕ) : ZMod 161682554881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (161682554881 - 1) / 11 = 14698414080 from by norm_num]
      have h2 : (31 : ZMod 161682554881) ^ 14698414080 = ((87496196605 : ℕ) : ZMod 161682554881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (161682554881 - 1) / 89 = 1816657920 from by norm_num]
      have h2 : (31 : ZMod 161682554881) ^ 1816657920 = ((114833206851 : ℕ) : ZMod 161682554881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_231828638827 : Nat.Prime 231828638827 := by
  refine lucas_primality 231828638827 (3 : ZMod 231828638827) ?_ (fun q hq hd => ?_)
  · rw [show 231828638827 - 1 = 231828638826 from by norm_num]
    reduce_mod_char
  · have e : 231828638827 - 1 = [2 ^ 1, 3 ^ 1, 29 ^ 1, 139 ^ 1, 2273 ^ 1, 4217 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 2 = 115914319413 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 115914319413 = ((231828638826 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 3 = 77276212942 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 77276212942 = ((220596364139 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 29 = 7994090994 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 7994090994 = ((105702497580 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 139 = 1667831934 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 1667831934 = ((89981218114 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 2273 = 101992362 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 101992362 = ((158396879870 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 4217 = 54974778 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 54974778 = ((67309039783 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_323365109761 : Nat.Prime 323365109761 := by
  refine lucas_primality 323365109761 (23 : ZMod 323365109761) ?_ (fun q hq hd => ?_)
  · rw [show 323365109761 - 1 = 323365109760 from by norm_num]
    reduce_mod_char
  · have e : 323365109761 - 1 = [2 ^ 20, 3 ^ 2, 5 ^ 1, 7 ^ 1, 11 ^ 1, 89 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323365109761 - 1) / 2 = 161682554880 from by norm_num]
      have h2 : (23 : ZMod 323365109761) ^ 161682554880 = ((323365109760 : ℕ) : ZMod 323365109761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323365109761 - 1) / 3 = 107788369920 from by norm_num]
      have h2 : (23 : ZMod 323365109761) ^ 107788369920 = ((243824470911 : ℕ) : ZMod 323365109761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323365109761 - 1) / 5 = 64673021952 from by norm_num]
      have h2 : (23 : ZMod 323365109761) ^ 64673021952 = ((223403792769 : ℕ) : ZMod 323365109761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323365109761 - 1) / 7 = 46195015680 from by norm_num]
      have h2 : (23 : ZMod 323365109761) ^ 46195015680 = ((302201451784 : ℕ) : ZMod 323365109761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323365109761 - 1) / 11 = 29396828160 from by norm_num]
      have h2 : (23 : ZMod 323365109761) ^ 29396828160 = ((276363038569 : ℕ) : ZMod 323365109761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323365109761 - 1) / 89 = 3633315840 from by norm_num]
      have h2 : (23 : ZMod 323365109761) ^ 3633315840 = ((166025110832 : ℕ) : ZMod 323365109761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_646730219521 : Nat.Prime 646730219521 := by
  refine lucas_primality 646730219521 (93 : ZMod 646730219521) ?_ (fun q hq hd => ?_)
  · rw [show 646730219521 - 1 = 646730219520 from by norm_num]
    reduce_mod_char
  · have e : 646730219521 - 1 = [2 ^ 21, 3 ^ 2, 5 ^ 1, 7 ^ 1, 11 ^ 1, 89 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (646730219521 - 1) / 2 = 323365109760 from by norm_num]
      have h2 : (93 : ZMod 646730219521) ^ 323365109760 = ((646730219520 : ℕ) : ZMod 646730219521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (646730219521 - 1) / 3 = 215576739840 from by norm_num]
      have h2 : (93 : ZMod 646730219521) ^ 215576739840 = ((238470838201 : ℕ) : ZMod 646730219521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (646730219521 - 1) / 5 = 129346043904 from by norm_num]
      have h2 : (93 : ZMod 646730219521) ^ 129346043904 = ((221372628197 : ℕ) : ZMod 646730219521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (646730219521 - 1) / 7 = 92390031360 from by norm_num]
      have h2 : (93 : ZMod 646730219521) ^ 92390031360 = ((254375314516 : ℕ) : ZMod 646730219521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (646730219521 - 1) / 11 = 58793656320 from by norm_num]
      have h2 : (93 : ZMod 646730219521) ^ 58793656320 = ((211618615694 : ℕ) : ZMod 646730219521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (646730219521 - 1) / 89 = 7266631680 from by norm_num]
      have h2 : (93 : ZMod 646730219521) ^ 7266631680 = ((178119698545 : ℕ) : ZMod 646730219521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_860444447189 : Nat.Prime 860444447189 := by
  refine lucas_primality 860444447189 (2 : ZMod 860444447189) ?_ (fun q hq hd => ?_)
  · rw [show 860444447189 - 1 = 860444447188 from by norm_num]
    reduce_mod_char
  · have e : 860444447189 - 1 = [2 ^ 2, 19 ^ 1, 27271 ^ 1, 415153 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (860444447189 - 1) / 2 = 430222223594 from by norm_num]
      have h2 : (2 : ZMod 860444447189) ^ 430222223594 = ((860444447188 : ℕ) : ZMod 860444447189) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (860444447189 - 1) / 19 = 45286549852 from by norm_num]
      have h2 : (2 : ZMod 860444447189) ^ 45286549852 = ((633552435264 : ℕ) : ZMod 860444447189) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (860444447189 - 1) / 27271 = 31551628 from by norm_num]
      have h2 : (2 : ZMod 860444447189) ^ 31551628 = ((453655953797 : ℕ) : ZMod 860444447189) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (860444447189 - 1) / 415153 = 2072596 from by norm_num]
      have h2 : (2 : ZMod 860444447189) ^ 2072596 = ((290531188411 : ℕ) : ZMod 860444447189) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1069660739759 : Nat.Prime 1069660739759 := by
  refine lucas_primality 1069660739759 (17 : ZMod 1069660739759) ?_ (fun q hq hd => ?_)
  · rw [show 1069660739759 - 1 = 1069660739758 from by norm_num]
    reduce_mod_char
  · have e : 1069660739759 - 1 = [2 ^ 1, 13 ^ 1, 73 ^ 1, 563 ^ 1, 1001017 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 2 = 534830369879 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 534830369879 = ((1069660739758 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 13 = 82281595366 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 82281595366 = ((1144950070 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 73 = 14652886846 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 14652886846 = ((1061627935906 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 563 = 1899930266 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 1899930266 = ((368040485674 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 1001017 = 1068574 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 1068574 = ((50491089679 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1277254085461 : Nat.Prime 1277254085461 := by
  refine lucas_primality 1277254085461 (2 : ZMod 1277254085461) ?_ (fun q hq hd => ?_)
  · rw [show 1277254085461 - 1 = 1277254085460 from by norm_num]
    reduce_mod_char
  · have e : 1277254085461 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 227 ^ 1, 2741 ^ 1, 34213 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1277254085461 - 1) / 2 = 638627042730 from by norm_num]
      have h2 : (2 : ZMod 1277254085461) ^ 638627042730 = ((1277254085460 : ℕ) : ZMod 1277254085461) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1277254085461 - 1) / 3 = 425751361820 from by norm_num]
      have h2 : (2 : ZMod 1277254085461) ^ 425751361820 = ((1047812401647 : ℕ) : ZMod 1277254085461) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1277254085461 - 1) / 5 = 255450817092 from by norm_num]
      have h2 : (2 : ZMod 1277254085461) ^ 255450817092 = ((397687640499 : ℕ) : ZMod 1277254085461) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1277254085461 - 1) / 227 = 5626669980 from by norm_num]
      have h2 : (2 : ZMod 1277254085461) ^ 5626669980 = ((1222527768111 : ℕ) : ZMod 1277254085461) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1277254085461 - 1) / 2741 = 465981060 from by norm_num]
      have h2 : (2 : ZMod 1277254085461) ^ 465981060 = ((537741237084 : ℕ) : ZMod 1277254085461) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1277254085461 - 1) / 34213 = 37332420 from by norm_num]
      have h2 : (2 : ZMod 1277254085461) ^ 37332420 = ((137931633827 : ℕ) : ZMod 1277254085461) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4485296422913 : Nat.Prime 4485296422913 := by
  refine lucas_primality 4485296422913 (3 : ZMod 4485296422913) ?_ (fun q hq hd => ?_)
  · rw [show 4485296422913 - 1 = 4485296422912 from by norm_num]
    reduce_mod_char
  · have e : 4485296422913 - 1 = [2 ^ 23, 503 ^ 1, 1063 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4485296422913 - 1) / 2 = 2242648211456 from by norm_num]
      have h2 : (3 : ZMod 4485296422913) ^ 2242648211456 = ((4485296422912 : ℕ) : ZMod 4485296422913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4485296422913 - 1) / 503 = 8917090304 from by norm_num]
      have h2 : (3 : ZMod 4485296422913) ^ 8917090304 = ((632022860276 : ℕ) : ZMod 4485296422913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4485296422913 - 1) / 1063 = 4219469824 from by norm_num]
      have h2 : (3 : ZMod 4485296422913) ^ 4219469824 = ((668862236023 : ℕ) : ZMod 4485296422913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_13562889751591 : Nat.Prime 13562889751591 := by
  refine lucas_primality 13562889751591 (6 : ZMod 13562889751591) ?_ (fun q hq hd => ?_)
  · rw [show 13562889751591 - 1 = 13562889751590 from by norm_num]
    reduce_mod_char
  · have e : 13562889751591 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 503 ^ 1, 15643 ^ 1, 57457 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13562889751591 - 1) / 2 = 6781444875795 from by norm_num]
      have h2 : (6 : ZMod 13562889751591) ^ 6781444875795 = ((13562889751590 : ℕ) : ZMod 13562889751591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13562889751591 - 1) / 3 = 4520963250530 from by norm_num]
      have h2 : (6 : ZMod 13562889751591) ^ 4520963250530 = ((4765861943083 : ℕ) : ZMod 13562889751591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13562889751591 - 1) / 5 = 2712577950318 from by norm_num]
      have h2 : (6 : ZMod 13562889751591) ^ 2712577950318 = ((601171651600 : ℕ) : ZMod 13562889751591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13562889751591 - 1) / 503 = 26963995530 from by norm_num]
      have h2 : (6 : ZMod 13562889751591) ^ 26963995530 = ((1996861145169 : ℕ) : ZMod 13562889751591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13562889751591 - 1) / 15643 = 867026130 from by norm_num]
      have h2 : (6 : ZMod 13562889751591) ^ 867026130 = ((1205480546483 : ℕ) : ZMod 13562889751591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13562889751591 - 1) / 57457 = 236052870 from by norm_num]
      have h2 : (6 : ZMod 13562889751591) ^ 236052870 = ((2259943784594 : ℕ) : ZMod 13562889751591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_31065037602817 : Nat.Prime 31065037602817 := by
  refine lucas_primality 31065037602817 (5 : ZMod 31065037602817) ?_ (fun q hq hd => ?_)
  · rw [show 31065037602817 - 1 = 31065037602816 from by norm_num]
    reduce_mod_char
  · have e : 31065037602817 - 1 = [2 ^ 19, 3 ^ 1, 7 ^ 1, 2821517 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 2 = 15532518801408 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 15532518801408 = ((31065037602816 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 3 = 10355012534272 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 10355012534272 = ((8563864821674 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 7 = 4437862514688 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 4437862514688 = ((8857347445025 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 2821517 = 11010048 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 11010048 = ((23804604093954 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]
    reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 = ((116503103764642 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 = ((10593569056013 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 = ((12829831376547 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 = ((65489195555553 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_151977745250209 : Nat.Prime 151977745250209 := by
  refine lucas_primality 151977745250209 (17 : ZMod 151977745250209) ?_ (fun q hq hd => ?_)
  · rw [show 151977745250209 - 1 = 151977745250208 from by norm_num]
    reduce_mod_char
  · have e : 151977745250209 - 1 = [2 ^ 5, 3 ^ 2, 37 ^ 1, 163 ^ 1, 577 ^ 1, 151643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151977745250209 - 1) / 2 = 75988872625104 from by norm_num]
      have h2 : (17 : ZMod 151977745250209) ^ 75988872625104 = ((151977745250208 : ℕ) : ZMod 151977745250209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151977745250209 - 1) / 3 = 50659248416736 from by norm_num]
      have h2 : (17 : ZMod 151977745250209) ^ 50659248416736 = ((77359160108590 : ℕ) : ZMod 151977745250209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151977745250209 - 1) / 37 = 4107506628384 from by norm_num]
      have h2 : (17 : ZMod 151977745250209) ^ 4107506628384 = ((128038624677732 : ℕ) : ZMod 151977745250209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151977745250209 - 1) / 163 = 932378805216 from by norm_num]
      have h2 : (17 : ZMod 151977745250209) ^ 932378805216 = ((79127591120372 : ℕ) : ZMod 151977745250209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151977745250209 - 1) / 577 = 263392972704 from by norm_num]
      have h2 : (17 : ZMod 151977745250209) ^ 263392972704 = ((21696979250474 : ℕ) : ZMod 151977745250209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151977745250209 - 1) / 151643 = 1002207456 from by norm_num]
      have h2 : (17 : ZMod 151977745250209) ^ 1002207456 = ((81764543091079 : ℕ) : ZMod 151977745250209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_206487726925483 : Nat.Prime 206487726925483 := by
  refine lucas_primality 206487726925483 (2 : ZMod 206487726925483) ?_ (fun q hq hd => ?_)
  · rw [show 206487726925483 - 1 = 206487726925482 from by norm_num]
    reduce_mod_char
  · have e : 206487726925483 - 1 = [2 ^ 1, 3 ^ 2, 18773 ^ 1, 611065913 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 2 = 103243863462741 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 103243863462741 = ((206487726925482 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 3 = 68829242308494 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 68829242308494 = ((2152959480421 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 18773 = 10999186434 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 10999186434 = ((204828111120102 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_611065913).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 611065913 = 337914 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 337914 = ((51630314293860 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]
    reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 = ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2327042503868417 : Nat.Prime 2327042503868417 := by
  refine lucas_primality 2327042503868417 (3 : ZMod 2327042503868417) ?_ (fun q hq hd => ?_)
  · rw [show 2327042503868417 - 1 = 2327042503868416 from by norm_num]
    reduce_mod_char
  · have e : 2327042503868417 - 1 = [2 ^ 17, 14431 ^ 1, 1230263 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2327042503868417 - 1) / 2 = 1163521251934208 from by norm_num]
      have h2 : (3 : ZMod 2327042503868417) ^ 1163521251934208 = ((2327042503868416 : ℕ) : ZMod 2327042503868417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2327042503868417 - 1) / 14431 = 161253031936 from by norm_num]
      have h2 : (3 : ZMod 2327042503868417) ^ 161253031936 = ((1981247777303027 : ℕ) : ZMod 2327042503868417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2327042503868417 - 1) / 1230263 = 1891500032 from by norm_num]
      have h2 : (3 : ZMod 2327042503868417) ^ 1891500032 = ((132441633644978 : ℕ) : ZMod 2327042503868417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]
    reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 = ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 = ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2663848877152141313 : Nat.Prime 2663848877152141313 := by
  refine lucas_primality 2663848877152141313 (3 : ZMod 2663848877152141313) ?_ (fun q hq hd => ?_)
  · rw [show 2663848877152141313 - 1 = 2663848877152141312 from by norm_num]
    reduce_mod_char
  · have e : 2663848877152141313 - 1 = [2 ^ 17, 19 ^ 1, 1069660739759 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2663848877152141313 - 1) / 2 = 1331924438576070656 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 1331924438576070656 = ((2663848877152141312 : ℕ) : ZMod 2663848877152141313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2663848877152141313 - 1) / 19 = 140202572481691648 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 140202572481691648 = ((1712054958658763820 : ℕ) : ZMod 2663848877152141313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1069660739759).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2663848877152141313 - 1) / 1069660739759 = 2490368 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 2490368 = ((2177351900160986599 : ℕ) : ZMod 2663848877152141313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_188981757975021318420037633 : Nat.Prime 188981757975021318420037633 := by
  refine lucas_primality 188981757975021318420037633 (5 : ZMod 188981757975021318420037633) ?_ (fun q hq hd => ?_)
  · rw [show 188981757975021318420037633 - 1 = 188981757975021318420037632 from by norm_num]
    reduce_mod_char
  · have e : 188981757975021318420037633 - 1 = [2 ^ 20, 3 ^ 2, 31 ^ 1, 37 ^ 1, 13669 ^ 1, 1277254085461 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (188981757975021318420037633 - 1) / 2 = 94490878987510659210018816 from by norm_num]
      have h2 : (5 : ZMod 188981757975021318420037633) ^ 94490878987510659210018816 = ((188981757975021318420037632 : ℕ) : ZMod 188981757975021318420037633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (188981757975021318420037633 - 1) / 3 = 62993919325007106140012544 from by norm_num]
      have h2 : (5 : ZMod 188981757975021318420037633) ^ 62993919325007106140012544 = ((119124213611872968847939642 : ℕ) : ZMod 188981757975021318420037633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (188981757975021318420037633 - 1) / 31 = 6096185741129719949033472 from by norm_num]
      have h2 : (5 : ZMod 188981757975021318420037633) ^ 6096185741129719949033472 = ((99846352614131517007009889 : ℕ) : ZMod 188981757975021318420037633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (188981757975021318420037633 - 1) / 37 = 5107615080405981578919936 from by norm_num]
      have h2 : (5 : ZMod 188981757975021318420037633) ^ 5107615080405981578919936 = ((57163852481855136931501980 : ℕ) : ZMod 188981757975021318420037633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (188981757975021318420037633 - 1) / 13669 = 13825573046676517552128 from by norm_num]
      have h2 : (5 : ZMod 188981757975021318420037633) ^ 13825573046676517552128 = ((81747507176766292372077976 : ℕ) : ZMod 188981757975021318420037633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1277254085461).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (188981757975021318420037633 - 1) / 1277254085461 = 147959407706112 from by norm_num]
      have h2 : (5 : ZMod 188981757975021318420037633) ^ 147959407706112 = ((161232707101981062275200354 : ℕ) : ZMod 188981757975021318420037633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_7751061099802522589358967058392886922693580423169 : Nat.Prime 7751061099802522589358967058392886922693580423169 := by
  refine lucas_primality 7751061099802522589358967058392886922693580423169 (3 : ZMod 7751061099802522589358967058392886922693580423169) ?_ (fun q hq hd => ?_)
  · rw [show 7751061099802522589358967058392886922693580423169 - 1 = 7751061099802522589358967058392886922693580423168 from by norm_num]
    reduce_mod_char
  · have e : 7751061099802522589358967058392886922693580423169 - 1 = [2 ^ 19, 229 ^ 1, 9920257 ^ 1, 49765687 ^ 1, 860444447189 ^ 1, 151977745250209 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7751061099802522589358967058392886922693580423169 - 1) / 2 = 3875530549901261294679483529196443461346790211584 from by norm_num]
      have h2 : (3 : ZMod 7751061099802522589358967058392886922693580423169) ^ 3875530549901261294679483529196443461346790211584 = ((7751061099802522589358967058392886922693580423168 : ℕ) : ZMod 7751061099802522589358967058392886922693580423169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7751061099802522589358967058392886922693580423169 - 1) / 229 = 33847428383417129211174528639270248570714324992 from by norm_num]
      have h2 : (3 : ZMod 7751061099802522589358967058392886922693580423169) ^ 33847428383417129211174528639270248570714324992 = ((7317832865302803289639208825019242716163535814959 : ℕ) : ZMod 7751061099802522589358967058392886922693580423169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7751061099802522589358967058392886922693580423169 - 1) / 9920257 = 781336723413770690553578103711717037441024 from by norm_num]
      have h2 : (3 : ZMod 7751061099802522589358967058392886922693580423169) ^ 781336723413770690553578103711717037441024 = ((472488813781789409441716099641041244148692805072 : ℕ) : ZMod 7751061099802522589358967058392886922693580423169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7751061099802522589358967058392886922693580423169 - 1) / 49765687 = 155751112203123461138172714432594629361664 from by norm_num]
      have h2 : (3 : ZMod 7751061099802522589358967058392886922693580423169) ^ 155751112203123461138172714432594629361664 = ((3213420233042156332432444397478977992925472261359 : ℕ) : ZMod 7751061099802522589358967058392886922693580423169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_860444447189).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7751061099802522589358967058392886922693580423169 - 1) / 860444447189 = 9008206311429622831302633002263642112 from by norm_num]
      have h2 : (3 : ZMod 7751061099802522589358967058392886922693580423169) ^ 9008206311429622831302633002263642112 = ((6651582849059389004638000146337658131704924579330 : ℕ) : ZMod 7751061099802522589358967058392886922693580423169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_151977745250209).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7751061099802522589358967058392886922693580423169 - 1) / 151977745250209 = 51001290268134592684338609955274752 from by norm_num]
      have h2 : (3 : ZMod 7751061099802522589358967058392886922693580423169) ^ 51001290268134592684338609955274752 = ((3636197304315504075223233290815393580250981455315 : ℕ) : ZMod 7751061099802522589358967058392886922693580423169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem fdvd_2 : 17 ∣ 1 + 2 ^ 4 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_2 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz17 : z ≠ 17)
    (hd : 1 + 2 ^ 4 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz hz17) (fdvd_2.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 17 g17 (by norm_num)

theorem fdvd_3 : 257 ∣ 1 + 2 ^ 8 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_3 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz11 : z ≠ 11) (hz43 : z ≠ 43) (hz257 : z ≠ 257)
    (hd : 1 + 2 ^ 8 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz hz257) (fdvd_3.trans hd)
  have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz hz43) 257 g257 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz hz11) 43 g43 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz hz3) 257 g257 11 g11 (by norm_num) (by norm_num)) (by norm_num)

theorem fdvd_4 : 65537 ∣ 1 + 2 ^ 16 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_4 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz65537 : z ≠ 65537)
    (hd : 1 + 2 ^ 16 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g65537 : 65537 ∈ P := S2 65537 (by norm_num) (by norm_num) (hnz hz65537) (fdvd_4.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 65537 g65537 (by norm_num)

theorem fdvd_5 : 641 ∣ 1 + 2 ^ 32 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_5 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz107 : z ≠ 107) (hz641 : z ≠ 641)
    (hd : 1 + 2 ^ 32 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g641 : 641 ∈ P := S2 641 (by norm_num) (by norm_num) (hnz hz641) (fdvd_5.trans hd)
  have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz hz107) 641 g641 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 107 g107 (by norm_num)

theorem fdvd_5_alt1 : 6700417 ∣ 1 + 2 ^ 32 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_5_alt1 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (hz335021 : z ≠ 335021) (hz3350209 : z ≠ 3350209) (hz6700417 : z ≠ 6700417)
    (hd : 1 + 2 ^ 32 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g6700417 : 6700417 ∈ P := S2 6700417 (by norm_num) (by norm_num) (hnz hz6700417) (fdvd_5_alt1.trans hd)
  have g3350209 : 3350209 ∈ P := S1 3350209 (by norm_num) (by norm_num) (hnz hz3350209) 6700417 g6700417 (by norm_num)
  have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz hz5) 3350209 g3350209 (by norm_num)
  have g335021 : 335021 ∈ P := S1 335021 (by norm_num) (by norm_num) (hnz hz335021) 3350209 g3350209 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz hz3) 335021 g335021 5 g5 (by norm_num) (by norm_num)) (by norm_num)

theorem fdvd_6 : 67280421310721 ∣ 1 + 2 ^ 64 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_6 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz67280421310721 : z ≠ 67280421310721)
    (hd : 1 + 2 ^ 64 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67280421310721 : 67280421310721 ∈ P := S2 67280421310721 prime_67280421310721 (by norm_num) (hnz hz67280421310721) (fdvd_6.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 67280421310721 g67280421310721 (by norm_num)

theorem fdvd_7 : 59649589127497217 ∣ 1 + 2 ^ 128 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_7 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz1440437 : z ≠ 1440437) (hz13562889751591 : z ≠ 13562889751591) (hz59649589127497217 : z ≠ 59649589127497217)
    (hd : 1 + 2 ^ 128 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g59649589127497217 : 59649589127497217 ∈ P := S2 59649589127497217 prime_59649589127497217 (by norm_num) (hnz hz59649589127497217) (fdvd_7.trans hd)
  have g13562889751591 : 13562889751591 ∈ P := S1 13562889751591 prime_13562889751591 (by norm_num) (hnz hz13562889751591) 59649589127497217 g59649589127497217 (by norm_num)
  have g1440437 : 1440437 ∈ P := S1 1440437 (by norm_num) (by norm_num) (hnz hz1440437) 13562889751591 g13562889751591 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz hz3) 59649589127497217 g59649589127497217 1440437 g1440437 (by norm_num) (by norm_num)) (by norm_num)

theorem fdvd_8 : 1238926361552897 ∣ 1 + 2 ^ 256 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_8 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz11621 : z ≠ 11621) (hz206487726925483 : z ≠ 206487726925483) (hz1238926361552897 : z ≠ 1238926361552897)
    (hd : 1 + 2 ^ 256 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1238926361552897 : 1238926361552897 ∈ P := S2 1238926361552897 prime_1238926361552897 (by norm_num) (hnz hz1238926361552897) (fdvd_8.trans hd)
  have g206487726925483 : 206487726925483 ∈ P := S1 206487726925483 prime_206487726925483 (by norm_num) (hnz hz206487726925483) 1238926361552897 g1238926361552897 (by norm_num)
  have g11621 : 11621 ∈ P := S1 11621 (by norm_num) (by norm_num) (hnz hz11621) 206487726925483 g206487726925483 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz hz3) 1238926361552897 g1238926361552897 11621 g11621 (by norm_num) (by norm_num)) (by norm_num)

theorem fdvd_9 : 2424833 ∣ 1 + 2 ^ 512 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_9 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz2424833 : z ≠ 2424833)
    (hd : 1 + 2 ^ 512 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2424833 : 2424833 ∈ P := S2 2424833 (by norm_num) (by norm_num) (hnz hz2424833) (fdvd_9.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 2424833 g2424833 (by norm_num)

theorem fdvd_10 : 45592577 ∣ 1 + 2 ^ 1024 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_10 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz45592577 : z ≠ 45592577)
    (hd : 1 + 2 ^ 1024 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g45592577 : 45592577 ∈ P := S2 45592577 (by norm_num) (by norm_num) (hnz hz45592577) (fdvd_10.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 45592577 g45592577 (by norm_num)

theorem fdvd_11 : 319489 ∣ 1 + 2 ^ 2048 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_11 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (hz743 : z ≠ 743) (hz319489 : z ≠ 319489)
    (hd : 1 + 2 ^ 2048 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g319489 : 319489 ∈ P := S2 319489 (by norm_num) (by norm_num) (hnz hz319489) (fdvd_11.trans hd)
  have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz hz5) 319489 g319489 (by norm_num)
  have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz hz743) 319489 g319489 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz hz3) 5 g5 743 g743 (by norm_num) (by norm_num)) (by norm_num)

theorem fkill_11_alt1 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz11 : z ≠ 11) (hz43 : z ≠ 43) (hz743 : z ≠ 743) (hz319489 : z ≠ 319489)
    (hd : 1 + 2 ^ 2048 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g319489 : 319489 ∈ P := S2 319489 (by norm_num) (by norm_num) (hnz hz319489) (fdvd_11.trans hd)
  have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz hz43) 319489 g319489 (by norm_num)
  have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz hz743) 319489 g319489 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz hz11) 43 g43 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz hz3) 743 g743 11 g11 (by norm_num) (by norm_num)) (by norm_num)

theorem fdvd_12 : 26017793 ∣ 1 + 2 ^ 4096 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_12 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz26017793 : z ≠ 26017793)
    (hd : 1 + 2 ^ 4096 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g26017793 : 26017793 ∈ P := S2 26017793 (by norm_num) (by norm_num) (hnz hz26017793) (fdvd_12.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 26017793 g26017793 (by norm_num)

theorem fdvd_13 : 2663848877152141313 ∣ 1 + 2 ^ 8192 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_13 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz2663848877152141313 : z ≠ 2663848877152141313)
    (hd : 1 + 2 ^ 8192 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2663848877152141313 : 2663848877152141313 ∈ P := S2 2663848877152141313 prime_2663848877152141313 (by norm_num) (hnz hz2663848877152141313) (fdvd_13.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 2663848877152141313 g2663848877152141313 (by norm_num)

theorem fdvd_15 : 2327042503868417 ∣ 1 + 2 ^ 32768 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_15 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz2327042503868417 : z ≠ 2327042503868417)
    (hd : 1 + 2 ^ 32768 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2327042503868417 : 2327042503868417 ∈ P := S2 2327042503868417 prime_2327042503868417 (by norm_num) (hnz hz2327042503868417) (fdvd_15.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 2327042503868417 g2327042503868417 (by norm_num)

theorem fdvd_16 : 825753601 ∣ 1 + 2 ^ 65536 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_16 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz113 : z ≠ 113) (hz3653777 : z ≠ 3653777) (hz825753601 : z ≠ 825753601)
    (hd : 1 + 2 ^ 65536 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g825753601 : 825753601 ∈ P := S2 825753601 prime_825753601 (by norm_num) (hnz hz825753601) (fdvd_16.trans hd)
  have g3653777 : 3653777 ∈ P := S1 3653777 (by norm_num) (by norm_num) (hnz hz3653777) 825753601 g825753601 (by norm_num)
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz hz113) 825753601 g825753601 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz hz3) 113 g113 3653777 g3653777 (by norm_num) (by norm_num)) (by norm_num)

theorem fdvd_16_alt1 : 188981757975021318420037633 ∣ 1 + 2 ^ 65536 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_16_alt1 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz7 : z ≠ 7) (hz1389171559 : z ≠ 1389171559) (hz188981757975021318420037633 : z ≠ 188981757975021318420037633)
    (hd : 1 + 2 ^ 65536 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g188981757975021318420037633 : 188981757975021318420037633 ∈ P := S2 188981757975021318420037633 prime_188981757975021318420037633 (by norm_num) (hnz hz188981757975021318420037633) (fdvd_16_alt1.trans hd)
  have g1389171559 : 1389171559 ∈ P := S1 1389171559 prime_1389171559 (by norm_num) (hnz hz1389171559) 188981757975021318420037633 g188981757975021318420037633 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz hz7) 1389171559 g1389171559 (by norm_num)

theorem fdvd_17 : 31065037602817 ∣ 1 + 2 ^ 131072 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_17 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz17 : z ≠ 17) (hz67 : z ≠ 67) (hz1028941 : z ≠ 1028941) (hz231828638827 : z ≠ 231828638827) (hz31065037602817 : z ≠ 31065037602817)
    (hd : 1 + 2 ^ 131072 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g31065037602817 : 31065037602817 ∈ P := S2 31065037602817 prime_31065037602817 (by norm_num) (hnz hz31065037602817) (fdvd_17.trans hd)
  have g231828638827 : 231828638827 ∈ P := S1 231828638827 prime_231828638827 (by norm_num) (hnz hz231828638827) 31065037602817 g31065037602817 (by norm_num)
  have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz hz67) 31065037602817 g31065037602817 (by norm_num)
  have g1028941 : 1028941 ∈ P := S1 1028941 (by norm_num) (by norm_num) (hnz hz1028941) 231828638827 g231828638827 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz hz17) 67 g67 1028941 g1028941 (by norm_num) (by norm_num)) (by norm_num)

theorem fdvd_17_alt1 : 7751061099802522589358967058392886922693580423169 ∣ 1 + 2 ^ 131072 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_17_alt1 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz7751061099802522589358967058392886922693580423169 : z ≠ 7751061099802522589358967058392886922693580423169)
    (hd : 1 + 2 ^ 131072 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g7751061099802522589358967058392886922693580423169 : 7751061099802522589358967058392886922693580423169 ∈ P := S2 7751061099802522589358967058392886922693580423169 prime_7751061099802522589358967058392886922693580423169 (by norm_num) (hnz hz7751061099802522589358967058392886922693580423169) (fdvd_17_alt1.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 7751061099802522589358967058392886922693580423169 g7751061099802522589358967058392886922693580423169 (by norm_num)

theorem fdvd_18 : 13631489 ∣ 1 + 2 ^ 262144 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_18 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz13631489 : z ≠ 13631489)
    (hd : 1 + 2 ^ 262144 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g13631489 : 13631489 ∈ P := S2 13631489 (by norm_num) (by norm_num) (hnz hz13631489) (fdvd_18.trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) 13631489 g13631489 (by norm_num)

theorem fdvd_19 : 70525124609 ∣ 1 + 2 ^ 524288 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_19 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz17 : z ≠ 17) (hz3467 : z ≠ 3467) (hz70525124609 : z ≠ 70525124609)
    (hd : 1 + 2 ^ 524288 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g70525124609 : 70525124609 ∈ P := S2 70525124609 prime_70525124609 (by norm_num) (hnz hz70525124609) (fdvd_19.trans hd)
  have g3467 : 3467 ∈ P := S1 3467 (by norm_num) (by norm_num) (hnz hz3467) 70525124609 g70525124609 (by norm_num)
  exact S6 17 (by norm_num) (by norm_num) (hnz hz17) 3467 g3467 (by norm_num)

theorem fdvd_19_alt1 : 646730219521 ∣ 1 + 2 ^ 524288 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_19_alt1 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz5 : z ≠ 5) (hz149 : z ≠ 149) (hz161682554881 : z ≠ 161682554881) (hz323365109761 : z ≠ 323365109761) (hz646730219521 : z ≠ 646730219521)
    (hd : 1 + 2 ^ 524288 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g646730219521 : 646730219521 ∈ P := S2 646730219521 prime_646730219521 (by norm_num) (hnz hz646730219521) (fdvd_19_alt1.trans hd)
  have g323365109761 : 323365109761 ∈ P := S1 323365109761 prime_323365109761 (by norm_num) (hnz hz323365109761) 646730219521 g646730219521 (by norm_num)
  have g161682554881 : 161682554881 ∈ P := S1 161682554881 prime_161682554881 (by norm_num) (hnz hz161682554881) 323365109761 g323365109761 (by norm_num)
  have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz hz149) 161682554881 g161682554881 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz hz5) 149 g149 (by norm_num)

theorem fdvd_21 : 4485296422913 ∣ 1 + 2 ^ 2097152 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_21 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz10487 : z ≠ 10487) (hz4485296422913 : z ≠ 4485296422913)
    (hd : 1 + 2 ^ 2097152 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4485296422913 : 4485296422913 ∈ P := S2 4485296422913 prime_4485296422913 (by norm_num) (hnz hz4485296422913) (fdvd_21.trans hd)
  have g10487 : 10487 ∈ P := S1 10487 (by norm_num) (by norm_num) (hnz hz10487) 4485296422913 g4485296422913 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz hz3) 4485296422913 g4485296422913 10487 g10487 (by norm_num) (by norm_num)) (by norm_num)

theorem okill3 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hd : 1 + 2 ^ 3 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  exact S5 3 (by norm_num) (by norm_num) (hnz hz3) ((by norm_num : 3 * 3 ∣ 1 + 2 ^ 3).trans hd)

theorem okill5 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz11 : z ≠ 11) (hd : 1 + 2 ^ 5 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g11 : 11 ∈ P := S2 11 (by norm_num) (by norm_num) (hnz hz11) ((by norm_num : 11 ∣ 1 + 2 ^ 5).trans hd)
  exact S4 3 (by norm_num) (by norm_num) (hnz hz3) ((by norm_num : 3 ∣ 1 + 2 ^ 5).trans hd) 11 g11 (by norm_num)

theorem okill7 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hz11 : z ≠ 11) (hz43 : z ≠ 43) (hd : 1 + 2 ^ 7 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz hz43) ((by norm_num : 43 ∣ 1 + 2 ^ 7).trans hd)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz hz11) 43 g43 (by norm_num)
  exact S4 3 (by norm_num) (by norm_num) (hnz hz3) ((by norm_num : 3 ∣ 1 + 2 ^ 7).trans hd) 11 g11 (by norm_num)

theorem okill_mod3 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hzc : z % 3 = 1 ∨ ¬ z ∣ 2 ^ m + 1) (hm : m % 6 = 5) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  obtain ⟨Q, hQ, hQm⟩ := exists_quot_mod (z := 2) (e := m) (Nat.odd_iff.mpr (by omega))
  have hQ3 : Q % 3 = 2 := by
    have : Q % (2 + 1) = m % (2 + 1) := hQm
    norm_num at this
    omega
  obtain ⟨c, hc, hcQ, hc3⟩ := exists_prime_mod3 Q hQ3
  have hcd : c ∣ 2 ^ m + 1 := by
    rw [add_comm, hQ]
    exact hcQ.mul_left _
  have hc2 : c ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hcd
    omega
  have hcz : z ≠ c := by
    rintro rfl
    rcases hzc with h | h
    · omega
    · exact h hcd
  have gc : c ∈ P := S2 c hc hc2 (hnz hcz) hcd
  have h3 : 3 ∣ 2 ^ m + 1 := by
    rw [add_comm, hQ]
    exact Dvd.intro Q rfl
  exact S4 3 (by norm_num) (by norm_num) (hnz hz3) h3 c gc (Nat.dvd_of_mod_eq_zero (by omega))

theorem tkill5 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz5 : z ≠ 5) (hd : 1 + 2 ^ 10 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  exact S5 5 (by norm_num) (by norm_num) (hnz hz5) ((by norm_num : 5 * 5 ∣ 1 + 2 ^ 10).trans hd)

theorem tkill7 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz5 : z ≠ 5) (hz29 : z ≠ 29) (hd : 1 + 2 ^ 14 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g29 : 29 ∈ P := S2 29 (by norm_num) (by norm_num) (hnz hz29) ((by norm_num : 29 ∣ 1 + 2 ^ 14).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (hnz hz5) ((by norm_num : 5 ∣ 1 + 2 ^ 14).trans hd) 29 g29 (by norm_num)

theorem five_not_dvd_of_odd {m : ℕ} (hm : m % 2 = 1) : ¬ 5 ∣ 2 ^ m + 1 := by
  have e : 2 ^ m = 16 ^ (m / 4) * 2 ^ (m % 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have h16 : 16 ^ (m / 4) % 5 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  intro hd
  have h0 : (2 ^ m + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  have h4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rw [e, Nat.add_mod, Nat.mul_mod, h16] at h0
  rcases h4 with h4 | h4 <;> rw [h4] at h0 <;> norm_num at h0

theorem two_adic_classes {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz5 : 5 ≤ z)
    (hz2100 : z < 2100) (hzn : z ∣ n)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1) :
    (padicValNat 2 n % 6 ≠ 3) ∧
    (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) ∧
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) ∧
    ((z % 3 = 1 ∨ z = 5) → padicValNat 2 n % 6 ≠ 5) ∧
    (z ≠ 5 → padicValNat 2 n % 20 ≠ 10) ∧
    (z ≠ 5 → z ≠ 29 → padicValNat 2 n % 28 ≠ 14) ∧
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) ∧
    (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) ∧
    (padicValNat 2 n % 32 ≠ 16) ∧
    (padicValNat 2 n % 64 ≠ 32) ∧
    (padicValNat 2 n % 128 ≠ 64) ∧
    (padicValNat 2 n % 256 ≠ 128) ∧
    (padicValNat 2 n % 512 ≠ 256) ∧
    (padicValNat 2 n % 1024 ≠ 512) ∧
    (padicValNat 2 n % 2048 ≠ 1024) ∧
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) ∧
    (padicValNat 2 n % 8192 ≠ 4096) ∧
    (padicValNat 2 n % 16384 ≠ 8192) ∧
    (padicValNat 2 n % 65536 ≠ 32768) ∧
    (padicValNat 2 n % 131072 ≠ 65536) ∧
    (padicValNat 2 n % 262144 ≠ 131072) ∧
    (padicValNat 2 n % 524288 ≠ 262144) ∧
    (padicValNat 2 n % 1048576 ≠ 524288) ∧
    (padicValNat 2 n % 4194304 ≠ 2097152) := by
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [← Nat.factorization_def n Nat.prime_two]
  have D : ∀ e0 : ℕ, n.factorization 2 % (2 * e0) = e0 → 1 + 2 ^ e0 ∣ 2 ^ n.factorization 2 + 1 :=
    fun e0 he => by
      have := one_add_pow_dvd_of_odd_mul (z := 2) he
      rwa [add_comm 1 (2 ^ n.factorization 2)] at this
  exact ⟨fun hr => okill3 hP hz E (by omega) (D 3 (by omega)),
    fun h11 hr => okill5 hP hz E (by omega) h11 (D 5 (by omega)),
    fun h11 h43 hr => okill7 hP hz E (by omega) h11 h43 (D 7 (by omega)),
    fun hz35 hr => okill_mod3 hP hz E (by omega) (by
      rcases hz35 with h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ five_not_dvd_of_odd (by omega))) hr,
    fun h5 hr => tkill5 hP hz E h5 (D 10 (by omega)),
    fun h5 h29 hr => tkill7 hP hz E h5 h29 (D 14 (by omega)),
    fun h17 hr => fkill_2 hP hz E (by omega) (by omega) (D 4 (by omega)),
    fun h11 h43 h257 hr => fkill_3 hP hz E (by omega) (by omega) (by omega) (by omega) (D 8 (by omega)),
    fun hr => fkill_4 hP hz E (by omega) (by omega) (D 16 (by omega)),
    fun hr => by
      by_cases hA0 : z ≠ 107 ∧ z ≠ 641
      · exact fkill_5 hP hz E (by omega) (by omega) (by omega) (D 32 (by omega))
      · exact fkill_5_alt1 hP hz E (by omega) (by omega) (by omega) (by omega) (by omega) (D 32 (by omega)),
    fun hr => fkill_6 hP hz E (by omega) (by omega) (D 64 (by omega)),
    fun hr => fkill_7 hP hz E (by omega) (by omega) (by omega) (by omega) (D 128 (by omega)),
    fun hr => fkill_8 hP hz E (by omega) (by omega) (by omega) (by omega) (D 256 (by omega)),
    fun hr => fkill_9 hP hz E (by omega) (by omega) (D 512 (by omega)),
    fun hr => fkill_10 hP hz E (by omega) (by omega) (D 1024 (by omega)),
    fun h743 hr => by
      by_cases hA0 : z ≠ 5 ∧ z ≠ 743
      · exact fkill_11 hP hz E (by omega) (by omega) (by omega) (by omega) (D 2048 (by omega))
      · exact fkill_11_alt1 hP hz E (by omega) (by omega) (by omega) (by omega) (by omega) (D 2048 (by omega)),
    fun hr => fkill_12 hP hz E (by omega) (by omega) (D 4096 (by omega)),
    fun hr => fkill_13 hP hz E (by omega) (by omega) (D 8192 (by omega)),
    fun hr => fkill_15 hP hz E (by omega) (by omega) (D 32768 (by omega)),
    fun hr => by
      by_cases hA0 : z ≠ 113
      · exact fkill_16 hP hz E (by omega) (by omega) (by omega) (by omega) (D 65536 (by omega))
      · exact fkill_16_alt1 hP hz E (by omega) (by omega) (by omega) (D 65536 (by omega)),
    fun hr => by
      by_cases hA0 : z ≠ 17 ∧ z ≠ 67
      · exact fkill_17 hP hz E (by omega) (by omega) (by omega) (by omega) (by omega) (D 131072 (by omega))
      · exact fkill_17_alt1 hP hz E (by omega) (by omega) (D 131072 (by omega)),
    fun hr => fkill_18 hP hz E (by omega) (by omega) (D 262144 (by omega)),
    fun hr => by
      by_cases hA0 : z ≠ 17
      · exact fkill_19 hP hz E (by omega) (by omega) (by omega) (D 524288 (by omega))
      · exact fkill_19_alt1 hP hz E (by omega) (by omega) (by omega) (by omega) (by omega) (D 524288 (by omega)),
    fun hr => fkill_21 hP hz E (by omega) (by omega) (by omega) (D 2097152 (by omega))⟩

theorem H2_two_adic_classes {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz5 : 5 ≤ z)
    (hz2100 : z < 2100) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    (padicValNat 2 n % 6 ≠ 3) ∧
    (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) ∧
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) ∧
    ((z % 3 = 1 ∨ z = 5) → padicValNat 2 n % 6 ≠ 5) ∧
    (z ≠ 5 → padicValNat 2 n % 20 ≠ 10) ∧
    (z ≠ 5 → z ≠ 29 → padicValNat 2 n % 28 ≠ 14) ∧
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) ∧
    (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) ∧
    (padicValNat 2 n % 32 ≠ 16) ∧
    (padicValNat 2 n % 64 ≠ 32) ∧
    (padicValNat 2 n % 128 ≠ 64) ∧
    (padicValNat 2 n % 256 ≠ 128) ∧
    (padicValNat 2 n % 512 ≠ 256) ∧
    (padicValNat 2 n % 1024 ≠ 512) ∧
    (padicValNat 2 n % 2048 ≠ 1024) ∧
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) ∧
    (padicValNat 2 n % 8192 ≠ 4096) ∧
    (padicValNat 2 n % 16384 ≠ 8192) ∧
    (padicValNat 2 n % 65536 ≠ 32768) ∧
    (padicValNat 2 n % 131072 ≠ 65536) ∧
    (padicValNat 2 n % 262144 ≠ 131072) ∧
    (padicValNat 2 n % 524288 ≠ 262144) ∧
    (padicValNat 2 n % 1048576 ≠ 524288) ∧
    (padicValNat 2 n % 4194304 ≠ 2097152) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  exact two_adic_classes h hz hz5 hz2100 hzn hs

theorem prime_2937316727 : Nat.Prime 2937316727 := by
  refine lucas_primality 2937316727 (5 : ZMod 2937316727) ?_ (fun q hq hd => ?_)
  · rw [show 2937316727 - 1 = 2937316726 from by norm_num]
    reduce_mod_char
  · have e : 2937316727 - 1 = [2 ^ 1, 2833 ^ 1, 518411 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2937316727 - 1) / 2 = 1468658363 from by norm_num]
      have h2 : (5 : ZMod 2937316727) ^ 1468658363 = ((2937316726 : ℕ) : ZMod 2937316727) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2937316727 - 1) / 2833 = 1036822 from by norm_num]
      have h2 : (5 : ZMod 2937316727) ^ 1036822 = ((559649464 : ℕ) : ZMod 2937316727) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2937316727 - 1) / 518411 = 5666 from by norm_num]
      have h2 : (5 : ZMod 2937316727) ^ 5666 = ((1096917264 : ℕ) : ZMod 2937316727) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  refine lucas_primality 761145015334071629 (2 : ZMod 761145015334071629) ?_ (fun q hq hd => ?_)
  · rw [show 761145015334071629 - 1 = 761145015334071628 from by norm_num]
    reduce_mod_char
  · have e : 761145015334071629 - 1 = [2 ^ 2, 13 ^ 1, 1439 ^ 1, 3463 ^ 1, 2937316727 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 2 = 380572507667035814 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 380572507667035814 = ((761145015334071628 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 13 = 58549616564159356 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 58549616564159356 = ((338322455532595746 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 1439 = 528940246931252 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 528940246931252 = ((329189789386551514 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 3463 = 219793536047956 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 219793536047956 = ((294223303145502828 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2937316727).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 2937316727 = 259129364 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 259129364 = ((48063209786497848 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  refine lucas_primality 643620696810643 (2 : ZMod 643620696810643) ?_ (fun q hq hd => ?_)
  · rw [show 643620696810643 - 1 = 643620696810642 from by norm_num]
    reduce_mod_char
  · have e : 643620696810643 - 1 = [2 ^ 1, 3 ^ 2, 127 ^ 1, 50153 ^ 1, 5613799 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 2 = 321810348405321 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 321810348405321 = ((643620696810642 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 3 = 214540232270214 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 214540232270214 = ((11262356464105 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 127 = 5067879502446 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 5067879502446 = ((371599021910739 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 50153 = 12833144514 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 12833144514 = ((250277297141578 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 5613799 = 114649758 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 114649758 = ((497809978569278 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  refine lucas_primality 8717008205877092841673 (10 : ZMod 8717008205877092841673) ?_ (fun q hq hd => ?_)
  · rw [show 8717008205877092841673 - 1 = 8717008205877092841672 from by norm_num]
    reduce_mod_char
  · have e : 8717008205877092841673 - 1 = [2 ^ 3, 3 ^ 2, 188107 ^ 1, 643620696810643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 2 = 4358504102938546420836 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 4358504102938546420836 = ((8717008205877092841672 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 3 = 2905669401959030947224 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 2905669401959030947224 = ((7343390186032111538464 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 188107 = 46340690170366296 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 46340690170366296 = ((2202464808706072287353 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_643620696810643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 643620696810643 = 13543704 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 13543704 = ((7313602266967842624858 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  refine lucas_primality 116928085873074369829035993834596371340386703423373313 (5 : ZMod 116928085873074369829035993834596371340386703423373313) ?_ (fun q hq hd => ?_)
  · rw [show 116928085873074369829035993834596371340386703423373313 - 1 = 116928085873074369829035993834596371340386703423373312 from by norm_num]
    reduce_mod_char
  · have e : 116928085873074369829035993834596371340386703423373313 - 1 = [2 ^ 16, 3 ^ 3, 9959563 ^ 1, 761145015334071629 ^ 1, 8717008205877092841673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 2 = 58464042936537184914517996917298185670193351711686656 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 58464042936537184914517996917298185670193351711686656 = ((116928085873074369829035993834596371340386703423373312 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 3 = 38976028624358123276345331278198790446795567807791104 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 38976028624358123276345331278198790446795567807791104 = ((49067573676489472842253551286141007228252506114172807 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 9959563 = 11740282768739388447970658334567126222343962624 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 11740282768739388447970658334567126222343962624 = ((42667818912291893027423909550891575419819132189033998 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_761145015334071629).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 761145015334071629 = 153621298855585163717133222561251328 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 153621298855585163717133222561251328 = ((113675781698961535315298001192578299458232658608361774 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_8717008205877092841673).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 8717008205877092841673 = 13413786371594821026416520658944 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 13413786371594821026416520658944 = ((88896328563985109771361010271091762988159944350705466 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_9661881871 : Nat.Prime 9661881871 := by
  refine lucas_primality 9661881871 (11 : ZMod 9661881871) ?_ (fun q hq hd => ?_)
  · rw [show 9661881871 - 1 = 9661881870 from by norm_num]
    reduce_mod_char
  · have e : 9661881871 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 127 ^ 1, 845309 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 2 = 4830940935 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 4830940935 = ((9661881870 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 3 = 3220627290 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 3220627290 = ((3357650980 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 5 = 1932376374 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 1932376374 = ((4559789779 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 127 = 76077810 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 76077810 = ((3475361764 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 845309 = 11430 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 11430 = ((41311167 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_603867617 : Nat.Prime 603867617 := by
  refine lucas_primality 603867617 (3 : ZMod 603867617) ?_ (fun q hq hd => ?_)
  · rw [show 603867617 - 1 = 603867616 from by norm_num]
    reduce_mod_char
  · have e : 603867617 - 1 = [2 ^ 5, 11 ^ 1, 1715533 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (603867617 - 1) / 2 = 301933808 from by norm_num]
      have h2 : (3 : ZMod 603867617) ^ 301933808 = ((603867616 : ℕ) : ZMod 603867617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (603867617 - 1) / 11 = 54897056 from by norm_num]
      have h2 : (3 : ZMod 603867617) ^ 54897056 = ((218029995 : ℕ) : ZMod 603867617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (603867617 - 1) / 1715533 = 352 from by norm_num]
      have h2 : (3 : ZMod 603867617) ^ 352 = ((321754386 : ℕ) : ZMod 603867617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem fdvd_14 : 116928085873074369829035993834596371340386703423373313 ∣ 1 + 2 ^ 16384 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

theorem fkill_14 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz3 : z ≠ 3) (hzc : z ≠ 116928085873074369829035993834596371340386703423373313) (hz1 : z ≠ 9661881871) (hz2 : z ≠ 603867617)
    (hd : 1 + 2 ^ 16384 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc h =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hnz : ∀ {c : ℕ}, z ≠ c → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h').symm
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g0 : 116928085873074369829035993834596371340386703423373313 ∈ P := S2 _ prime_116928085873074369829035993834596371340386703423373313 (by norm_num) (hnz hzc) (fdvd_14.trans hd)
  have g1 : 9661881871 ∈ P := S1 _ prime_9661881871 (by norm_num) (hnz hz1) _ g0 (by norm_num)
  have g2 : 603867617 ∈ P := S1 _ prime_603867617 (by norm_num) (hnz hz2) _ g1 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz hz3) _ g2 (by norm_num)

theorem H2_two_adic_r14 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz5 : 5 ≤ z)
    (hz2100 : z < 2100) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    padicValNat 2 n % 32768 ≠ 16384 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [← Nat.factorization_def n Nat.prime_two]
  intro hr
  have hd : 1 + 2 ^ 16384 ∣ 2 ^ n.factorization 2 + 1 := by
    have := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 16384) (e := n.factorization 2) (by omega)
    rwa [add_comm 1 (2 ^ n.factorization 2)] at this
  exact fkill_14 hP hz E (by omega) (by omega) (by omega) (by omega) hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
