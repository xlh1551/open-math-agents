import FermatFiveCollision

namespace FermatSuccessor
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- Binary modular powering. The natural-number fuel has one step for each
binary digit of the exponent. -/
def powDigits (p x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%p
  | fuel+1, k =>
    if k=0 then 1%p else
    let y := powDigits p x fuel (k/2)
    (y*y*(if k%2=0 then 1 else x))%p

theorem powDigits_cast (p x fuel k : ℕ) (bound : k<2^fuel) :
    ((powDigits p x fuel k : ℕ) : ZMod p) = (x:ZMod p)^k := by
  induction fuel generalizing k with
  | zero =>
    have : k=0 := by simpa using bound
    subst k
    simp [powDigits,ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at bound
    by_cases z : k=0
    · subst k; simp [powDigits,ZMod.natCast_mod]
    rw [powDigits,if_neg z,ZMod.natCast_mod]
    push_cast
    rw [ih _ (by omega)]
    split_ifs with ev
    · conv_rhs => rw [show k=k/2+k/2 by omega,pow_add]
      simp
    · conv_rhs => rw [show k=k/2+k/2+1 by omega,pow_succ,pow_add]

def modPower (p x k : ℕ) := powDigits p x (k.log2+1) k

theorem modPower_cast (p x k : ℕ) : ((modPower p x k : ℕ) : ZMod p)=(x:ZMod p)^k :=
  powDigits_cast p x _ k (by rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) _)

private theorem prime30649 : Nat.Prime 30649 := by
  refine lucas_primality 30649 (7 : ZMod 30649) ?_ (fun q hq hd => ?_)
  · rw [show 30649-1=30648 by decide]
    reduce_mod_char
  · have e : 30649-1=[2^3,3^1,1277^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30649-1)/2=15324 by decide]
      have h2 : (7 : ZMod 30649)^15324 = ((30648 : ℕ) : ZMod 30649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30649-1)/3=10216 by decide]
      have h2 : (7 : ZMod 30649)^10216 = ((14750 : ℕ) : ZMod 30649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30649-1)/1277=24 by decide]
      have h2 : (7 : ZMod 30649)^24 = ((13399 : ℕ) : ZMod 30649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide

private theorem prime29423041 : Nat.Prime 29423041 := by
  refine lucas_primality 29423041 (11 : ZMod 29423041) ?_ (fun q hq hd => ?_)
  · rw [show 29423041-1=29423040 by decide]
    reduce_mod_char
  · have e : 29423041-1=[2^6,3^1,5^1,30649^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29423041-1)/2=14711520 by decide]
      have h2 : (11 : ZMod 29423041)^14711520 = ((29423040 : ℕ) : ZMod 29423041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29423041-1)/3=9807680 by decide]
      have h2 : (11 : ZMod 29423041)^9807680 = ((4924276 : ℕ) : ZMod 29423041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29423041-1)/5=5884608 by decide]
      have h2 : (11 : ZMod 29423041)^5884608 = ((27948881 : ℕ) : ZMod 29423041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime30649).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29423041-1)/30649=960 by decide]
      have h2 : (11 : ZMod 29423041)^960 = ((12180620 : ℕ) : ZMod 29423041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide

/-- A unitary-perfect candidate cannot have the five-exponent at 8 modulo 16
or 16 modulo 32. -/
theorem no_eight_sixteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    n.factorization 5%16≠8 ∧ n.factorization 5%32≠16 := by
  let e := n.factorization 5
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,_,_,s6,s7,_⟩ := facts hP (hK5 _) E
  have lift {d j : ℕ} (eq : e=d*(2*j+1)) : 5^d+1∣5^e+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (5^d) 1
  constructor
  · intro r
    change e%16=8 at r
    have seed := (by decide : 17∣5^8+1).trans (lift (j:=e/16) (by omega))
    have pm := s7 _ (by decide : Nat.Prime 17) (by decide) (by decide) (by simpa only [Nat.add_comm 1] using seed)
    exact s6 3 Nat.prime_three (by decide) (by decide) _ pm (by decide)
  · intro r
    change e%32=16 at r
    have seed := (by decide : 29423041∣5^16+1).trans (lift (j:=e/32) (by omega))
    have pm := s7 _ prime29423041 (by decide) (by decide) (by simpa only [Nat.add_comm 1] using seed)
    have child := s1 11 (by decide) (by decide) (by decide) _ pm (by decide)
    obtain ⟨p,t,pp,pr,_,pd,_,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
    have root := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
    have eq := s3 3 Nat.prime_three (by decide) (by decide) 11 child p root (by decide) (by omega)
    omega

end FermatSuccessor
