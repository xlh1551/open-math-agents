import FiveWeightSieve

namespace UniformFive
open FermatSuccessor EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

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

private theorem prime11670779 : Nat.Prime 11670779 := by
  refine lucas_primality 11670779 (2 : ZMod 11670779) ?_ (fun q hq hd => ?_)
  · rw [show 11670779-1=11670778 by decide]
    reduce_mod_char
  · have e : 11670779-1=[2^1,7^1,389^1,2143^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11670779-1)/2=5835389 by decide]
      have h2 : (2 : ZMod 11670779)^5835389 = ((11670778 : ℕ) : ZMod 11670779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11670779-1)/7=1667254 by decide]
      have h2 : (2 : ZMod 11670779)^1667254 = ((5398181 : ℕ) : ZMod 11670779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11670779-1)/389=30002 by decide]
      have h2 : (2 : ZMod 11670779)^30002 = ((10776343 : ℕ) : ZMod 11670779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11670779-1)/2143=5446 by decide]
      have h2 : (2 : ZMod 11670779)^5446 = ((4376835 : ℕ) : ZMod 11670779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide

private theorem prime23341559 : Nat.Prime 23341559 := by
  refine lucas_primality 23341559 (13 : ZMod 23341559) ?_ (fun q hq hd => ?_)
  · rw [show 23341559-1=23341558 by decide]
    reduce_mod_char
  · have e : 23341559-1=[2^1,11670779^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23341559-1)/2=11670779 by decide]
      have h2 : (13 : ZMod 23341559)^11670779 = ((23341558 : ℕ) : ZMod 23341559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime11670779).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23341559-1)/11670779=2 by decide]
      have h2 : (13 : ZMod 23341559)^2 = ((169 : ℕ) : ZMod 23341559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide

theorem half_period_residue {s e L k : ℕ} (sp : s.Prime) (s2 : s≠2) (odd : Odd L)
    (seed : (5:ZMod s)^e= -1) (mid : (5:ZMod s)^(L*2^k)= -1) :
    e%(2^(k+1))=2^k := by
  let y := (5:ZMod s)^L
  have different : (-1:ZMod s)≠1 := by
    intro eq
    have z : ((2:ℕ):ZMod s)=0 := by push_cast; linear_combination -eq
    exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
  have ym : y^(2^k)= -1 := by simpa [y,pow_mul] using mid
  have yr : y^e= -1 := by
    dsimp [y]; rw [←pow_mul,Nat.mul_comm,pow_mul,seed,odd.neg_pow,one_pow]
  have ord : orderOf y=2^(k+1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [pow_succ,pow_mul,ym]; ring
    · intro p pp pd
      have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow pd)
      subst p
      simpa only [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),ym] using different
  have pos : 0<orderOf y := by rw [ord]; positivity
  have same := (orderOf_pos_iff.mp pos).pow_eq_pow_iff_modEq.mp (yr.trans ym.symm)
  change e%orderOf y=2^k%orderOf y at same
  rw [ord,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : k<k+1))] at same
  exact same

private theorem lift {e d j : ℕ} (eq : e=d*(2*j+1)) : 5^d+1∣5^e+1 := by
  rw [eq,pow_mul]
  simpa only [one_pow] using (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (5^d) 1

/-- Three residue classes of e are impossible for every unitary-perfect n
whose only repeated odd prime is five, with no condition on m. -/
theorem forbidden_residues {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    let e := n.factorization 5
    e%16≠8 ∧ e%32≠16 ∧ e%56≠28 := by
  let e := n.factorization 5
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,_,s3,_,_,s6,s7,_⟩ := facts hP (hK5 _) E
  refine ⟨?_,?_,?_⟩
  · intro r
    change e%16=8 at r
    have seed := (by decide : 17∣5^8+1).trans (lift (e:=e) (j:=e/16) (by omega))
    have root := s7 _ (by decide : Nat.Prime 17) (by decide) (by decide) (by simpa only [Nat.add_comm 1] using seed)
    exact s6 3 Nat.prime_three (by decide) (by decide) _ root (by decide)
  · intro r
    change e%32=16 at r
    have step := lift (e:=e) (d:=16) (j:=e/32) (by omega)
    have u := (by decide : 2593∣5^16+1).trans step
    have v := (by decide : 29423041∣5^16+1).trans step
    have root := s7 _ (by norm_num : Nat.Prime 2593) (by decide) (by decide) (by simpa only [Nat.add_comm 1] using u)
    have child := s1 _ (by norm_num : Nat.Prime 1297) (by decide) (by decide) _ root (by decide)
    have other := s7 _ prime29423041 (by decide) (by decide) (by simpa only [Nat.add_comm 1] using v)
    have eq := s3 11 (by decide) (by decide) (by decide) _ child _ other (by decide) (by decide)
    contradiction
  · intro r
    change e%56=28 at r
    have seed := (by decide : 59509429687890001∣5^28+1).trans (lift (e:=e) (j:=e/56) (by omega))
    have root := s7 _ prime59509429687890001 (by decide) (by decide) (by simpa only [Nat.add_comm 1] using seed)
    have child := s1 _ prime29754714843945001 (by decide) (by decide) _ root (by decide)
    have one := s1 83 (by norm_num) (by decide) (by decide) _ child (by decide)
    have two := s1 _ prime23341559 (by decide) (by decide) _ child (by decide)
    have eq := s3 3 Nat.prime_three (by decide) (by decide) _ one _ two (by decide) (by decide)
    contradiction

private theorem neg_of_dvd {p e : ℕ} (dv : p∣5^e+1) : (5:ZMod p)^e= -1 := by
  rw [eq_neg_iff_add_eq_zero]
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr dv

theorem forbidden_roots {e : ℕ} (h8 : e%16≠8) (h28 : e%56≠28) :
    ¬1249∣5^e+1 ∧ ¬31249∣5^e+1 := by
  constructor
  · intro d
    exact h8 (half_period_residue (k:=3) (by norm_num : Nat.Prime 1249) (by decide)
      (by decide : Odd 39) (neg_of_dvd d) (by decide +kernel))
  · intro d
    have neg := neg_of_dvd d
    have rem := half_period_residue (k:=2) (by norm_num : Nat.Prime 31249) (by decide)
      (by decide : Odd 217) neg (by decide +kernel)
    let y := (5:ZMod 31249)^248
    have ord : orderOf y=7 := by
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro p pp pd
      have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 7)).mp pd
      subst p;decide +kernel
    have yp : y^e=1 := by
      dsimp [y];rw [←pow_mul,Nat.mul_comm,pow_mul,neg];decide +kernel
    have dv := orderOf_dvd_of_pow_eq_one yp
    rw [ord] at dv
    change e%8=4 at rem
    exact h28 (by omega)

/-- An exponent passing the three numerical residue tests alone cannot
admit any of the certified prime weights, independently of any unitary model. -/
theorem check_without_model {a e : ℕ} {cert : WeightEvidence} (valid : checkWeight a cert=true)
    (allow : e%16≠8 ∧ e%32≠16 ∧ e%56≠28)
    (sp : (exceptionalPrime a).Prime) : ¬exceptionalPrime a∣5^e+1 := by
  let s := exceptionalPrime a
  intro dvd
  have ge := sp.two_le
  change 2≤2*5^a-1 at ge
  have s2 : s≠2 := by dsimp [s,exceptionalPrime]; omega
  have pos := sp.pos
  let : Fact s.Prime := ⟨sp⟩
  have neg : (5:ZMod s)^e= -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  cases cert with
  | factor d =>
    obtain ⟨hd,hlo,hhi⟩ := of_decide_eq_true valid
    exact Nat.not_prime_of_dvd_of_lt hd hlo hhi sp
  | fermat =>
    have nonzero : (2:ZMod s)≠0 := by
      intro z
      exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 s).mp (by simpa using z)))
    have eq := (modPower_cast s 2 (s-1)).trans (ZMod.pow_card_sub_one_eq_one nonzero)
    exact (of_decide_eq_true valid) ((ZMod.natCast_eq_natCast_iff' _ 1 _).mp (by simpa using eq))
  | oddPeriod t =>
    obtain ⟨ho,eval⟩ := of_decide_eq_true valid
    let L := (s-1)/2^t
    have odd : Odd L := Nat.odd_iff.mpr ho
    have good : (5:ZMod s)^L=1 := by
      simpa only [show modPower s 5 L=1 from eval,Nat.cast_one,Nat.cast_ofNat] using (modPower_cast s 5 L).symm
    have eq : (-1:ZMod s)=1 := by
      calc _ = ((5:ZMod s)^e)^L := by rw [neg,odd.neg_pow,one_pow]
           _ = ((5:ZMod s)^L)^e := by rw [←pow_mul,Nat.mul_comm,pow_mul]
           _ = _ := by rw [good,one_pow]
    have z : ((2:ℕ):ZMod s)=0 := by push_cast; linear_combination -eq
    exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
  | halfPeriod k t =>
    obtain ⟨hk,ho,eval⟩ := of_decide_eq_true valid
    let L := (s-1)/2^t
    have mid : (5:ZMod s)^(L*2^k)= -1 := by
      have value := (modPower_cast s 5 (L*2^k)).symm
      rw [show modPower s 5 (L*2^k)=s-1 from eval,Nat.cast_sub (by exact pos : 1≤s)] at value
      simpa using value
    have r := half_period_residue sp s2 (Nat.odd_iff.mpr ho) neg mid
    have no := And.intro allow.1 allow.2.1
    rcases hk with rfl|rfl
    · exact no.1 r
    · exact no.2 r
  | seedCollision =>
    rcases of_decide_eq_true valid with eq|eq
    · exact (forbidden_roots allow.1 allow.2.2).1 (eq ▸ dvd)
    · exact (forbidden_roots allow.1 allow.2.2).2 (eq ▸ dvd)

end UniformFive
