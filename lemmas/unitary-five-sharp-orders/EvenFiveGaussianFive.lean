import EvenFiveFullOrders
import EvenFiveQuantitativeEstimate
import EvenFiveSmallIndices
import EvenFiveTotientAtFive

namespace EvenFiveOrders.Gaussian
open Polynomial OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect exists_quot_mod)

private abbrev G := GaussianInt
private def z : G := ⟨1,1⟩
private def N (a : G) : ℕ := a.norm.natAbs

private theorem norm_product (a b : G) : N (a*b)=N a*N b := by
  simp only [N,Zsqrtd.norm_mul,Int.natAbs_mul]

private theorem norm_divides {a b : G} (h : a∣b) : N a∣N b := by
  obtain ⟨c,rfl⟩ := h
  rw [norm_product]
  exact dvd_mul_right .. 

private theorem seed_split {d : ℕ} (od : Odd d) :
    N (z^d-1)*N ((-z)^d-1)=4^d+1 := by
  have fourth : z^4=(-4:G) := by decide
  have conj : star (z^2)=-(z^2) := by decide
  let W := (z^2)^d
  have wc : star W= -W := by dsimp [W]; rw [star_pow,conj,od.neg_pow]
  have w2 : W^2=-(4^d:G) := by
    dsimp [W]
    calc ((z^2)^d)^2 = (z^4)^d := by rw [←pow_mul,←pow_mul,←pow_mul]; congr 1; ring
         _ = _ := by rw [fourth,od.neg_pow]
  have mul : (z^d-1)*((-z)^d-1)=1-W := by
    rw [od.neg_pow]
    change _=1-(z^2)^d
    rw [←pow_mul,Nat.mul_comm 2 d,pow_mul]
    ring
  have val : (1-W).norm=(4:ℤ)^d+1 := by
    apply Int.cast_injective (α:=G)
    rw [Zsqrtd.norm_eq_mul_conj,star_sub,star_one,wc]
    push_cast
    linear_combination -w2
  rw [← norm_product,mul,N,val]
  exact_mod_cast (show ((4:ℤ)^d+1).natAbs=4^d+1 by
    rw [←Nat.cast_ofNat (R:=ℤ) (n:=4),←Nat.cast_pow,←Nat.cast_one (R:=ℤ),←Nat.cast_add,Int.natAbs_natCast])

private theorem large_eval {v : G} (rad : ‖GaussianInt.toComplex v‖^2=2) {d : ℕ}
    (od : Odd d) (tot : 16≤d.totient) : 25<N ((cyclotomic d G).eval v) := by
  let c := GaussianInt.toComplex
  let F := fun j => c ((cyclotomic j G).eval v)
  have product (j : ℕ) (hj : 0<j) : ∏ i∈j.divisors,F i = (c v)^j-1 := by
    have E := congrArg (Polynomial.eval v) (prod_cyclotomic_eq_X_pow_sub_one hj G)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at E
    change ∏ i∈j.divisors,c ((cyclotomic i G).eval v) = _
    rw [←map_prod,E,map_sub,map_pow,map_one]
  have size := complex_factor_quantitative (c v) rad F product od
  let a := (cyclotomic d G).eval v
  have val : ((N a:ℕ):ℝ)=‖c a‖^2 := by
    rw [N,GaussianInt.natCast_natAbs_norm,GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]
  change ‖c v‖^d.totient/16 < ‖c a‖ at size
  have radius : 1≤‖c v‖ := by change ‖c v‖^2=2 at rad; nlinarith [norm_nonneg (c v)]
  have floor := pow_le_pow_right₀ radius tot
  have value : ‖c v‖^16=256 := by
    calc ‖c v‖^16 = (‖c v‖^2)^8 := by ring
         _ = 256 := by rw [rad]; norm_num
  rw [value] at floor
  have more : 5<‖c a‖ := by linarith
  change 25<N a
  exact_mod_cast (show (25:ℝ)<(N a:ℝ) by rw [val]; nlinarith only [more,sq_nonneg (‖c a‖-5)])

private theorem cyclo_dvd_square (v : G) {d : ℕ} (od : Odd d) :
    (cyclotomic d G).eval v ∣ (cyclotomic d G).eval (v^2) := by
  have E := congrArg (Polynomial.eval v) (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two od.not_two_dvd_nat G)
  rw [expand_eval,eval_mul] at E
  rw [E]
  exact dvd_mul_left ..

private theorem repeated_from_exponent {b u p : ℕ} (hu : Odd u) (pp : p.Prime)
    (pd : p∣u) (ps : p∣b^u+1) : p^2∣b^u+1 := by
  let : Fact p.Prime := ⟨pp⟩
  have op := hu.of_dvd_nat pd
  obtain ⟨k,hk⟩ := pd
  let A := b^k
  have he : b^u=A^p := by dsimp [A]; rw [hk,Nat.mul_comm p k,pow_mul]
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ps
  rw [he] at hz
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have pa : p ∣ A+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  obtain ⟨Q,H,M⟩ := exists_quot_mod (z:=A) op
  have MM : Q ≡ p [MOD p] := Nat.ModEq.of_dvd pa M
  have pq : p∣Q := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using MM)
  rw [he,Nat.add_comm (A^p) 1,H,pow_two]
  exact Nat.mul_dvd_mul pa pq

private theorem binary_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    2^(padicValNat 2 n)+1∣2*n := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  rw [←prod_eq_two_mul h,←Nat.factorization_def n Nat.prime_two,Nat.add_comm]
  exact Finset.dvd_prod_of_mem (fun p => 1+p^(n.factorization p)) two


private theorem prime_away_five {x y : ℕ} (big : 25<x) (dv : x∣y*y) (no : ¬25∣y) :
    ∃ p, p.Prime ∧ p≠5 ∧ p∣x := by
  have yn : y≠0 := by rintro rfl; exact no (dvd_zero _)
  have small : y.factorization 5<2 := by
    by_contra! bad
    exact no ((Nat.prime_five.pow_dvd_iff_le_factorization yn).mpr bad)
  by_contra! none
  have only : ∀ {p}, Nat.Prime p → p∣x → p=5 := by
    intro p pp pd
    by_contra ne
    exact none p pp ne pd
  have eq := Nat.eq_prime_pow_of_unique_prime_dvd (show x≠0 by omega) only
  have high : 3≤x.primeFactorsList.length := by
    by_contra! low
    interval_cases j : x.primeFactorsList.length <;> simp at eq <;> omega
  have px : 5^3∣x := eq ▸ (show 5^3∣5^x.primeFactorsList.length from pow_dvd_pow 5 high)
  have powers := px.trans dv
  have val := (Nat.prime_five.pow_dvd_iff_le_factorization (mul_ne_zero yn yn)).mp powers
  rw [Nat.factorization_mul yn yn,Finsupp.add_apply] at val
  omega

private theorem half_witness {v : G} {n d t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (hm : padicValNat 2 n=2*t) (hv : v^4=(-4:G)) (ht : Odd t) (hd : d∣t) (five : 5∣d)
    (seedDiv : N (v^d-1)∣4^t+1) (high : 25<N ((cyclotomic d G).eval v)) :
    ∃ p : ℕ, p.Prime ∧ p≠5 ∧ p∣N (v^d-1) ∧ p∣4^t+1 ∧ orderOf (4:ZMod p)=2*d := by
  have od := ht.of_dvd_nat hd
  let I := (cyclotomic d ℤ).eval (-4:ℤ)
  have evalI : (cyclotomic d G).eval (-4:G)=(I:G) := by
    simpa only [map_cyclotomic_int,Int.cast_neg,Int.cast_ofNat,Int.coe_castRingHom] using
      eval_intCast_map (Int.castRingHom G) (cyclotomic d ℤ) (-4)
  have a := (cyclo_dvd_square v od).trans (cyclo_dvd_square (v^2) od)
  rw [←pow_mul,show 2*2=4 by rfl,hv,evalI] at a
  have nn := norm_divides a
  change _ ∣ (Zsqrtd.norm (I:G)).natAbs at nn
  rw [Zsqrtd.norm_intCast,Int.natAbs_mul] at nn
  have no : ¬25∣I.natAbs := by
    obtain ⟨j,hj⟩ := five
    have oj := od.of_dvd_nat (show j∣d from ⟨5,hj.trans (Nat.mul_comm _ _)⟩)
    have jp : 0<j := by have := Nat.odd_iff.mp oj; omega
    dsimp [I]
    rw [hj]
    apply cyclotomic_no25 jp
    rw [oj.neg_pow]
    have pos : (0:ℤ)<4^j := by positivity
    omega
  obtain ⟨p,pp,p5,pN⟩ := prime_away_five high nn no
  have rootDiv := eval_dvd (x:=v) (cyclotomic.dvd_X_pow_sub_one d G)
  simp only [eval_sub,eval_pow,eval_X,eval_one] at rootDiv
  have half := pN.trans (norm_divides rootDiv)
  have seed := half.trans seedDiv
  have pi := pN.trans nn
  have absI : p∣I.natAbs := (pp.dvd_mul.mp pi).elim id id
  have divI : (p:ℤ)∣I := Int.natAbs_dvd_natAbs.mp (by simpa using absI)
  have p2 : p≠2 := by
    intro eq
    have tn : t≠0 := by have := Nat.odd_iff.mp ht; omega
    have even := (by decide : 2∣4).trans (dvd_pow_self 4 tn)
    subst p
    omega
  have bn := binary_dvd h
  rw [hm,pow_mul] at bn
  have pnd : ¬p∣d := by
    intro pd
    have repeated := repeated_from_exponent ht pp (pd.trans hd) seed
    have powdiv := repeated.trans (show 4^t+1∣2*n from bn)
    have pc := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
    exact p5 ((hs p).mp ⟨pp,p2,pc.dvd_of_dvd_mul_left powdiv⟩)
  let : Fact p.Prime := ⟨pp⟩
  let : NeZero (d:ZMod p) := ⟨fun eq => pnd ((ZMod.natCast_eq_zero_iff _ _).mp eq)⟩
  have ev := eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic d ℤ) (-4)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd I p).mpr divI
  have root : (cyclotomic d (ZMod p)).IsRoot (-4:ZMod p) := by
    simpa [Polynomial.IsRoot,map_cyclotomic_int] using
      ev.trans (show (Int.castRingHom (ZMod p)) I=0 from zero)
  have prim := (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm
  have negord : orderOf (-1:ZMod p)=2 := by simp [orderOf_neg_one,ringChar.eq (ZMod p) p,p2]
  have cop : (orderOf (-1:ZMod p)).Coprime (orderOf (-4:ZMod p)) := by
    rw [negord,prim]
    exact Nat.coprime_two_left.mpr od
  have prod := (Commute.all (-1:ZMod p) (-4)).orderOf_mul_eq_mul_orderOf_of_coprime cop
  exact ⟨p,pp,p5,half,seed,by simpa only [neg_mul_neg,one_mul,negord,prim] using prod⟩


/-- For five-divisible indices other than five, both Gaussian factors
supply a prime of the required exact order even if the seed contains 25. -/
theorem double_at_five_multiples {n t d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (hm : padicValNat 2 n=2*t)
    (ht : Odd t) (hd : d∣t) (five : 5∣d) (d5 : d≠5) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣4^t+1 ∧ q∣4^t+1 ∧
      orderOf (4:ZMod p)=2*d ∧ orderOf (4:ZMod q)=2*d := by
  by_cases d15 : d=15
  · subst d
    obtain ⟨pd,qd,po,qo⟩ := index_fifteen ht hd
    exact ⟨61,1321,by norm_num,by norm_num,by decide,pd,qd,po,qo⟩
  have od := ht.of_dvd_nat hd
  have tot := five_totient_cutoff od five d5 d15
  have scal : ‖GaussianInt.toComplex z‖^2=2 := by
    rw [Complex.sq_norm]
    change Complex.normSq (((⟨1,1⟩:G):ℂ))=2
    norm_num [Complex.normSq_apply]
  have scalNeg : ‖GaussianInt.toComplex (-z)‖^2=2 := by rwa [map_neg,norm_neg]
  have fact := seed_split od
  have baseDiv := odd_divisor_seed (b:=4) ht hd
  have L := (dvd_mul_right (N (z^d-1)) (N ((-z)^d-1))).trans (fact ▸ baseDiv)
  have R := (dvd_mul_left (N ((-z)^d-1)) (N (z^d-1))).trans (fact ▸ baseDiv)
  obtain ⟨p,pp,p5,pl,pseed,po⟩ := half_witness (v:=z) h hs hm (by decide) ht hd five L (large_eval scal od tot)
  obtain ⟨q,qq,_,qr,qseed,qo⟩ := half_witness (v:=-z) h hs hm (by decide) ht hd five R (large_eval scalNeg od tot)
  refine ⟨p,q,pp,qq,?_,pseed,qseed,po,qo⟩
  rintro rfl
  have p2 : p≠2 := by
    rintro rfl
    have tn : t≠0 := by have := Nat.odd_iff.mp ht; omega
    have even := (by decide : 2∣4).trans (dvd_pow_self 4 tn)
    omega
  have bn := binary_dvd h
  rw [hm,pow_mul] at bn
  have sq := (Nat.mul_dvd_mul pl qr).trans (fact ▸ (baseDiv.trans (show 4^t+1∣2*n from bn)))
  apply p5
  apply (hs p).mp
  refine ⟨pp,p2,?_⟩
  apply (((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2).dvd_of_dvd_mul_left
  simpa only [pow_two] using sq

#print axioms double_at_five_multiples
end EvenFiveOrders.Gaussian
