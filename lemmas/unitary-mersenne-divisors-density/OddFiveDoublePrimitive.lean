import OddFiveDivisorCount
namespace OddFiveSeeds

/-- If a squarefree factor exceeds the entire preceding seed, it contains a
prime absent from that seed. -/
private theorem fresh_factor {x N : ℕ} (sq : Squarefree x) (n0 : 0<N) (larger : N<x) :
    ∃ p : ℕ, p.Prime ∧ p∣x ∧ ¬p∣N := by
  by_contra! none
  have sub : x.primeFactors ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp,none p pp pd,n0.ne'⟩
  have dv := (Nat.prod_primeFactors_dvd_iff n0.ne').mpr sub
  rw [Nat.prod_primeFactors_of_squarefree sq] at dv
  exact (Nat.not_le_of_lt larger) (Nat.le_of_dvd n0 dv)

/-- The Sophie Germain factors at an odd prime-power index d exceed the
entire seed from the preceding index s, provided d≥5. -/
private theorem large_halves {s d : ℕ} (ho : Odd d) (large : 5≤d) (gap : 2*s+2≤d) :
    ∃ L R : ℕ, 4^d+1 = L*R ∧ 4^s+1<L ∧ 4^s+1<R := by
  let a := 2^d
  let b := 2^((d+1)/2)
  have de : 2*((d+1)/2)=d+1 := by have := Nat.odd_iff.mp ho; omega
  have bs : b*b=2*a := by dsimp [a,b]; rw [←pow_two,←pow_mul,Nat.mul_comm _ 2,de,pow_succ,Nat.mul_comm]
  have ae : 4^d=a*a := by dsimp [a]; rw [←pow_two,←pow_mul,Nat.mul_comm d 2,pow_mul]; rfl
  have se : 4^s=2^(2*s) := by rw [pow_mul]; rfl
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 2*s≤d-2 by omega)
  have hi := Nat.pow_le_pow_right (by decide : 0<2) (show (d+1)/2≤d-2 by omega)
  have id : a=2^(d-2)*4 := by
    dsimp [a]
    conv_lhs => rw [show d=d-2+2 by omega,pow_add]
    rfl
  have pos : 0<2^(d-2) := by positivity
  have enough : 4^s+b<a := by rw [se,id]; dsimp [b]; omega
  let L := a+1-b
  let R := a+1+b
  have Lb : L+b=a+1 := Nat.sub_add_cancel (by omega)
  have arith (x y z : ℕ) (h : x+z<y) : x+1<y+1-z ∧ x+1<y+1+z := by omega
  obtain ⟨left,right⟩ := arith _ _ _ enough
  refine ⟨L,R,?_,left,right⟩
  rw [ae]
  dsimp [R]
  nlinarith only [congrArg (·*(a+1)) Lb,congrArg (·*b) Lb,bs]

private theorem exact_new_order {p r k : ℕ} (pp : p.Prime) (p2 : p≠2) (rr : r.Prime) (ro : Odd r)
    (cur : p∣4^(r^(k+1))+1) (old : ¬ p∣4^(r^k)+1) :
    orderOf (4:ZMod p)=2*r^(k+1) := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact r.Prime := ⟨rr⟩
  have sig (j : ℕ) (od : Odd j) : (-4:ZMod p)^j=1 ↔ p∣4^j+1 := by
    rw [od.neg_pow,←ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have notprev := fun h => old ((sig _ ro.pow).mp h)
  have now := (sig _ ro.pow).mpr cur
  have ord := orderOf_eq_prime_pow (x:=(-4:ZMod p)) (p:=r) (n:=k) notprev now
  have negord : orderOf (-1:ZMod p)=2 := by simp [orderOf_neg_one,ringChar.eq (ZMod p) p,p2]
  have cop : (orderOf (-1:ZMod p)).Coprime (orderOf (-4:ZMod p)) := by
    rw [negord,ord]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_two_left).mpr ro)
  have product := (Commute.all (-1:ZMod p) (-4)).orderOf_mul_eq_mul_orderOf_of_coprime cop
  simpa only [neg_mul_neg,one_mul,negord,ord] using product

/-- For every prime-power divisor d≥5 of an odd exponent t, a squarefree
4^t+1 contains two different primes of exact order 2d for the base four. -/
theorem two_primitive_primes {t r k : ℕ} (to' : Odd t) (sq : Squarefree (4^t+1))
    (rr : r.Prime) (hd : r^(k+1) ∣ t) (big : 5≤r^(k+1)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣4^t+1 ∧ q∣4^t+1 ∧
      orderOf (4:ZMod p)=2*r^(k+1) ∧ orderOf (4:ZMod q)=2*r^(k+1) := by
  let s := r^k
  let d := r^(k+1)
  have ro := to'.of_dvd_nat ((dvd_pow_self r (Nat.succ_ne_zero k)).trans hd)
  have od : Odd d := ro.pow
  have ss : 0<s := pow_pos rr.pos _
  have ge : 3≤r := by have := rr.two_le; have := Nat.odd_iff.mp ro; omega
  have dval : d=s*r := pow_succ _ _
  have gap : 2*s+2≤d := by
    by_cases hos : s=1
    · dsimp [d] at *; omega
    · have two : 2≤s := by omega
      nlinarith only [two,dval,Nat.mul_le_mul_left s ge]
  obtain ⟨L,R,eq,left,right⟩ := large_halves od big gap
  have sd := odd_divisor_seed (b:=4) to' hd
  have base := sq.squarefree_of_dvd sd
  change Squarefree (4^d+1) at base
  rw [eq,Nat.squarefree_mul_iff] at base
  obtain ⟨cop,lSq,rSq⟩ := base
  obtain ⟨p,pp,pl,po⟩ := fresh_factor lSq (Nat.succ_pos _) left
  obtain ⟨q,qp,qr,qo⟩ := fresh_factor rSq (Nat.succ_pos _) right
  have lp : p ∣ 4^d+1 := eq ▸ pl.mul_right R
  have rq : q ∣ 4^d+1 := eq ▸ qr.mul_left L
  have ne : p≠q := by rintro rfl; exact pp.not_dvd_one (cop ▸ Nat.dvd_gcd pl qr)
  have tn : ¬2∣4^d+1 := by
    have d0 : d≠0 := by change 5≤d at big; omega
    have dd := (show 2∣4 by decide).trans (dvd_pow_self 4 d0)
    omega
  exact ⟨p,q,pp,qp,ne,lp.trans sd,rq.trans sd,
    exact_new_order pp (fun e => tn (e ▸ lp)) rr ro lp po,
    exact_new_order qp (fun e => tn (e ▸ rq)) rr ro rq qo⟩

#print axioms two_primitive_primes
end OddFiveSeeds
