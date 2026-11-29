import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
namespace FermatSuccessor
theorem prime390001 : Nat.Prime 390001 := by
  refine lucas_primality 390001 (7 : ZMod 390001) ?_ (fun q hq hd => ?_)
  · rw [show 390001-1=390000 by decide]
    reduce_mod_char
  · have e : 390001-1=[2^4,3^1,5^4,13^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (390001-1)/2=195000 by decide]
      have h2 : (7 : ZMod 390001)^195000 = ((390000 : ℕ) : ZMod 390001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (390001-1)/3=130000 by decide]
      have h2 : (7 : ZMod 390001)^130000 = ((624 : ℕ) : ZMod 390001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (390001-1)/5=78000 by decide]
      have h2 : (7 : ZMod 390001)^78000 = ((147860 : ℕ) : ZMod 390001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (390001-1)/13=30000 by decide]
      have h2 : (7 : ZMod 390001)^30000 = ((315971 : ℕ) : ZMod 390001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide

theorem prime59509429687890001 : Nat.Prime 59509429687890001 := by
  refine lucas_primality 59509429687890001 (22 : ZMod 59509429687890001) ?_ (fun q hq hd => ?_)
  · rw [show 59509429687890001-1=59509429687890000 by decide]
    reduce_mod_char
  · have e : 59509429687890001-1=[2^4,3^2,5^4,7^1,13^1,31^1,601^1,390001^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59509429687890001-1)/2=29754714843945000 by decide]
      have h2 : (22 : ZMod 59509429687890001)^29754714843945000 = ((59509429687890000 : ℕ) : ZMod 59509429687890001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59509429687890001-1)/3=19836476562630000 by decide]
      have h2 : (22 : ZMod 59509429687890001)^19836476562630000 = ((47343618569315113 : ℕ) : ZMod 59509429687890001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59509429687890001-1)/5=11901885937578000 by decide]
      have h2 : (22 : ZMod 59509429687890001)^11901885937578000 = ((18015995908260728 : ℕ) : ZMod 59509429687890001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59509429687890001-1)/7=8501347098270000 by decide]
      have h2 : (22 : ZMod 59509429687890001)^8501347098270000 = ((59509429443749376 : ℕ) : ZMod 59509429687890001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59509429687890001-1)/13=4577648437530000 by decide]
      have h2 : (22 : ZMod 59509429687890001)^4577648437530000 = ((15880862869163333 : ℕ) : ZMod 59509429687890001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59509429687890001-1)/31=1919659022190000 by decide]
      have h2 : (22 : ZMod 59509429687890001)^1919659022190000 = ((53328826706576417 : ℕ) : ZMod 59509429687890001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59509429687890001-1)/601=99017353890000 by decide]
      have h2 : (22 : ZMod 59509429687890001)^99017353890000 = ((45442218348425151 : ℕ) : ZMod 59509429687890001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime390001).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59509429687890001-1)/390001=152587890000 by decide]
      have h2 : (22 : ZMod 59509429687890001)^152587890000 = ((11785300371927430 : ℕ) : ZMod 59509429687890001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide

theorem prime29754714843945001 : Nat.Prime 29754714843945001 := by
  refine lucas_primality 29754714843945001 (29 : ZMod 29754714843945001) ?_ (fun q hq hd => ?_)
  · rw [show 29754714843945001-1=29754714843945000 by decide]
    reduce_mod_char
  · have e : 29754714843945001-1=[2^3,3^2,5^4,7^1,13^1,31^1,601^1,390001^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29754714843945001-1)/2=14877357421972500 by decide]
      have h2 : (29 : ZMod 29754714843945001)^14877357421972500 = ((29754714843945000 : ℕ) : ZMod 29754714843945001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29754714843945001-1)/3=9918238281315000 by decide]
      have h2 : (29 : ZMod 29754714843945001)^9918238281315000 = ((29541376366429302 : ℕ) : ZMod 29754714843945001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29754714843945001-1)/5=5950942968789000 by decide]
      have h2 : (29 : ZMod 29754714843945001)^5950942968789000 = ((10754338246032706 : ℕ) : ZMod 29754714843945001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29754714843945001-1)/7=4250673549135000 by decide]
      have h2 : (29 : ZMod 29754714843945001)^4250673549135000 = ((1514905240024431 : ℕ) : ZMod 29754714843945001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29754714843945001-1)/13=2288824218765000 by decide]
      have h2 : (29 : ZMod 29754714843945001)^2288824218765000 = ((4451869297174457 : ℕ) : ZMod 29754714843945001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29754714843945001-1)/31=959829511095000 by decide]
      have h2 : (29 : ZMod 29754714843945001)^959829511095000 = ((18923201788542184 : ℕ) : ZMod 29754714843945001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29754714843945001-1)/601=49508676945000 by decide]
      have h2 : (29 : ZMod 29754714843945001)^49508676945000 = ((10658591994907887 : ℕ) : ZMod 29754714843945001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime390001).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29754714843945001-1)/390001=76293945000 by decide]
      have h2 : (29 : ZMod 29754714843945001)^76293945000 = ((25250557672973904 : ℕ) : ZMod 29754714843945001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
end FermatSuccessor
