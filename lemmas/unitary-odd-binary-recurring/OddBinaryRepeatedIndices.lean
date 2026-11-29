import OddBinaryLargePrimes
namespace OddBinaryIndices
open OddBinarySources FourEightSupplier EvenFiveSource

theorem binary_layer_order {q r k : ℕ} (qp : q.Prime) (q2 : q≠2) (rp : r.Prime) (ro : Odd r)
    (hit : q∣2^(r^(k+1))+1) (new : ¬q∣2^(r^k)+1) :
    orderOf (2:ZMod q)=2*r^(k+1) := by
  let : Fact q.Prime := ⟨qp⟩
  let : Fact r.Prime := ⟨rp⟩
  have kill : (-(2:ZMod q))^(r^(k+1))=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at z
    rw [(ro.pow).neg_pow];linear_combination -z
  have prev : (-(2:ZMod q))^(r^k)≠1 := by
    intro eq
    apply new
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [(ro.pow).neg_pow] at eq
    linear_combination -eq
  have ord := orderOf_eq_prime_pow prev kill
  have sign : orderOf (-1:ZMod q)=2 := by simp [orderOf_neg_one,ringChar.eq (ZMod q) q,q2]
  have cop : (orderOf (-1:ZMod q)).Coprime (orderOf (-(2:ZMod q))) := by
    rw [sign,ord];exact Nat.coprime_two_left.mpr ro.pow
  have both := (Commute.all (-1:ZMod q) (-2)).orderOf_mul_eq_mul_orderOf_of_coprime cop
  simpa only [neg_mul_neg,one_mul,sign,ord] using both

def BlockedSupplier (s : ℕ) : Prop := s.Prime ∧ 5<s ∧ s≤250000 ∧
  (s%3=2 ∨ ∃ a∈required, s∣a+1)

theorem forbidden_successor {n v s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (blocked : BlockedSupplier s) (large : 199<v) (vm : v∈simple n) : ¬s∣v+1 := by
  obtain ⟨sp,lo,_,kind⟩ := blocked
  have G := full_graph h hs mo (dvd_refl _)
  intro sv
  rcases kind with three|⟨a,am,sa⟩
  · exact G.noThree (G.child vm sp (by omega) (by omega) sv) (by omega)
  · have bound : required.all (fun x => decide (x≤199))=true := by decide
    have le := of_decide_eq_true (List.all_eq_true.mp bound a am)
    have eq := G.unique vm (G.fixed _ am) sp (by omega) (by omega) sv sa
    omega

theorem double_repeated_index {n r k s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (rp : r.Prime) (dv : r^(k+1)∣padicValNat 2 n) (kp : 0<k) (sup : BlockedSupplier s)
    (bad : s∣2^(r^(k+1))+2^(r^k)+2) :
    ∃ p q : ℕ, p≠q ∧ p∈largeBinary n ∧ q∈largeBinary n ∧
      orderOf (2:ZMod p)=2*r^(k+1) ∧ orderOf (2:ZMod q)=2*r^(k+1) := by
  let b := r^k
  let a := r^(k+1)
  have bp : 0<b := pow_pos rp.pos _
  have ab : a=b*r := pow_succ ..
  have rt := (dvd_pow_self r (Nat.succ_ne_zero k)).trans dv
  have rl := odd_prime_lower_bound h hs mo rp rt
  have ro := mo.of_dvd_nat rt
  have den : 2^b+1∣2^a+1 := by
    rw [ab,pow_mul]
    simpa only [one_pow] using ro.nat_add_dvd_pow_add_pow (2^b) 1
  obtain ⟨v,eqn⟩ := den
  have vb : 199<v := by
    have bb := Nat.mul_le_mul_left b (show 11≤r by omega)
    have grow := Nat.pow_le_pow_right (n:=2) (by decide) (show b+10≤a by omega)
    rw [pow_add] at grow
    have two := Nat.two_pow_pos b
    by_contra! low
    have le := Nat.mul_le_mul_left (2^b+1) low
    rw [←eqn] at le
    norm_num at grow
    omega
  have inc := OddFiveSeeds.odd_divisor_seed (b:=2) mo dv
  have den : 2^b+1∣2^a+1 := ⟨v,eqn⟩
  have vd : v∣2^a+1 := eqn ▸ dvd_mul_left _ _
  have seed := vd.trans inc
  have C := odd_core h hs mo
  have cop := Nat.coprime_of_squarefree_mul (eqn ▸ C.square.squarefree_of_dvd inc : Squarefree ((2^b+1)*v))
  have ⟨sp,lo,cut,_⟩ := sup
  have ns : ¬s∣2^b+1 := fun d => (show s≠3 by omega)
    (only_three_through_250000 h hs mo sp ((d.trans den).trans inc) cut)
  have sv : s∣v+1 := by
    have prod : s∣(2^b+1)*(v+1) := by
      rw [Nat.mul_add,←eqn,Nat.mul_one]
      change s∣2^a+2^b+2 at bad
      rwa [show 2^a+1+(2^b+1)=2^a+2^b+2 by omega]
    exact (sp.dvd_mul.mp prod).resolve_left ns
  have G := graph h hs mo (dvd_refl _)
  have composite : ¬v.Prime := fun pr => forbidden_successor h hs mo sup vb (G.root _ pr (by omega) (by omega) seed) sv
  obtain ⟨p,q,pp,qp,ne,pv,qv⟩ := squarefree_composite_pair (by omega) (C.square.squarefree_of_dvd seed) composite
  have huge : 4000000<2*a := by
    have low := Nat.pow_le_pow_right (n:=r) rp.pos (show 2≤k+1 by omega)
    have nr := Nat.pow_le_pow_left (show 1501≤r by omega) 2
    change r^2≤a at low
    norm_num at nr
    omega
  have spec {z : ℕ} (zp : z.Prime) (zv : z∣v) :
      z∈largeBinary n ∧ orderOf (2:ZMod z)=2*a := by
    have hit := zv.trans vd
    have za : z≠2 := by
      intro eq
      have two := dvd_pow_self 2 (show a≠0 by dsimp [a];positivity)
      rw [eq] at hit
      omega
    have prev : ¬z∣2^b+1 := fun zd => zp.not_dvd_one (cop ▸ Nat.dvd_gcd zd zv)
    have ord := binary_layer_order zp za rp ro hit prev
    let : Fact z.Prime := ⟨zp⟩
    have nz : (2:ZMod z)≠0 := fun eq => za ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using eq)))
    have divides := ZMod.orderOf_dvd_card_sub_one nz
    rw [ord] at divides
    have upper := Nat.le_of_dvd (show 0<z-1 by have := zp.two_le;omega) divides
    change 2*a≤z-1 at upper
    have sd := zv.trans seed
    have sm := G.root z zp za (by omega) sd
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp sm).1,by omega,sd⟩,ord⟩
  exact ⟨p,q,ne,(spec pp pv).1,(spec qp qv).1,(spec pp pv).2,(spec qp qv).2⟩
end OddBinaryIndices
