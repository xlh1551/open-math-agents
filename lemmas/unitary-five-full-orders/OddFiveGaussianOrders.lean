import OddFiveCyclotomicEstimate
import OddFiveTotientThreshold
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

namespace OddFiveSeeds
open Polynomial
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
    (od : Odd d) (tot : 8≤d.totient) : 1<N ((cyclotomic d G).eval v) := by
  let c := GaussianInt.toComplex
  let F := fun j => c ((cyclotomic j G).eval v)
  have product (j : ℕ) (hj : 0<j) : ∏ i∈j.divisors,F i = (c v)^j-1 := by
    have E := congrArg (Polynomial.eval v) (prod_cyclotomic_eq_X_pow_sub_one hj G)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at E
    change ∏ i∈j.divisors,c ((cyclotomic i G).eval v) = _
    rw [←map_prod,E,map_sub,map_pow,map_one]
  have size := complex_factor_large (c v) rad F product od tot
  let a := (cyclotomic d G).eval v
  have val : ((N a:ℕ):ℝ)=‖c a‖^2 := by
    rw [N,GaussianInt.natCast_natAbs_norm,GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]
  change 1<‖c a‖ at size
  change 1<N a
  exact_mod_cast (show (1:ℝ)<(N a:ℝ) by rw [val]; nlinarith only [size,sq_nonneg (‖c a‖-1)])

private theorem cyclo_dvd_square (v : G) {d : ℕ} (od : Odd d) :
    (cyclotomic d G).eval v ∣ (cyclotomic d G).eval (v^2) := by
  have E := congrArg (Polynomial.eval v) (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two od.not_two_dvd_nat G)
  rw [expand_eval,eval_mul] at E
  rw [E]
  exact dvd_mul_left ..

private theorem split_witness {v : G} {d t : ℕ} (hv : v^4=(-4:G)) (ht : Odd t) (hd : d∣t)
    (sq : Squarefree (4^t+1)) (seedDiv : N (v^d-1)∣4^t+1) (high : 1<N ((cyclotomic d G).eval v)) :
    ∃ p : ℕ, p.Prime ∧ p∣N (v^d-1) ∧ p∣4^t+1 ∧ orderOf (4:ZMod p)=2*d := by
  have od := ht.of_dvd_nat hd
  obtain ⟨p,pp,pN⟩ := Nat.exists_prime_and_dvd high.ne'
  have rootDiv := eval_dvd (x:=v) (cyclotomic.dvd_X_pow_sub_one d G)
  simp only [eval_sub,eval_pow,eval_X,eval_one] at rootDiv
  have half := pN.trans (norm_divides rootDiv)
  have seed := half.trans seedDiv
  let I := (cyclotomic d ℤ).eval (-4:ℤ)
  have evalI : (cyclotomic d G).eval (-4:G)=(I:G) := by
    simpa only [map_cyclotomic_int,Int.cast_neg,Int.cast_ofNat,Int.coe_castRingHom] using
      eval_intCast_map (Int.castRingHom G) (cyclotomic d ℤ) (-4)
  have a := (cyclo_dvd_square v od).trans (cyclo_dvd_square (v^2) od)
  rw [←pow_mul,show 2*2=4 by rfl,hv,evalI] at a
  have pi := pN.trans (norm_divides a)
  change p∣(Zsqrtd.norm (I:G)).natAbs at pi
  rw [Zsqrtd.norm_intCast,Int.natAbs_mul] at pi
  have absI : p∣I.natAbs := (pp.dvd_mul.mp pi).elim id id
  have divI : (p:ℤ)∣I := Int.natAbs_dvd_natAbs.mp (by simpa using absI)
  have p2 : p≠2 := by
    intro eq
    have tn : t≠0 := by have := Nat.odd_iff.mp ht; omega
    have even := (by decide : 2∣4).trans (dvd_pow_self 4 tn)
    subst p
    omega
  have pnd : ¬p∣d := by
    intro pd
    have cp := exponent_coprime ht sq
    exact pp.not_dvd_one (cp ▸ Nat.dvd_gcd (pd.trans hd) seed)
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
  exact ⟨p,pp,half,seed,by simpa only [neg_mul_neg,one_mul,negord,prim] using prod⟩

/-- Every divisor d≥5, including divisors with arbitrarily many different
prime factors, forces two distinct odd primes of order 2d for the base four. -/
theorem two_primitive_all_divisors {d t : ℕ} (ht : Odd t) (sq : Squarefree (4^t+1))
    (hd : d∣t) (big : 5≤d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣4^t+1 ∧ q∣4^t+1 ∧
      orderOf (4:ZMod p)=2*d ∧ orderOf (4:ZMod q)=2*d := by
  have od := ht.of_dvd_nat hd
  rcases totient_large_or_prime_power big od with tot|power
  · have scal : ‖GaussianInt.toComplex z‖^2=2 := by
      rw [Complex.sq_norm]
      change Complex.normSq (((⟨1,1⟩:G):ℂ))=2
      norm_num [Complex.normSq_apply]
    have scalNeg : ‖GaussianInt.toComplex (-z)‖^2=2 := by rwa [map_neg,norm_neg]
    have fact := seed_split od
    have baseDiv := odd_divisor_seed (b:=4) ht hd
    have cop := Nat.coprime_of_squarefree_mul (fact ▸ sq.squarefree_of_dvd baseDiv)
    have L := (dvd_mul_right (N (z^d-1)) (N ((-z)^d-1))).trans (fact ▸ baseDiv)
    have R := (dvd_mul_left (N ((-z)^d-1)) (N (z^d-1))).trans (fact ▸ baseDiv)
    obtain ⟨p,pp,pl,pseed,po⟩ := split_witness (v:=z) (by decide) ht hd sq L (large_eval scal od tot)
    obtain ⟨q,qq,qr,qseed,qo⟩ := split_witness (v:=-z) (by decide) ht hd sq R (large_eval scalNeg od tot)
    exact ⟨p,q,pp,qq,by rintro rfl; exact pp.not_dvd_one (cop ▸ Nat.dvd_gcd pl qr),pseed,qseed,po,qo⟩
  · obtain ⟨r,k,rr,rfl⟩ := (isPrimePow_iff_pow_succ d).mp power
    exact two_primitive_primes ht sq (Nat.prime_iff.mpr rr) hd big

#print axioms two_primitive_all_divisors
end OddFiveSeeds
