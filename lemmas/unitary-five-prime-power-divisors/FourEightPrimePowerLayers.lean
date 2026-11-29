import FourEightPrimitiveCofactor
import UnitarySupplierParity
namespace FourEightSupplier
open EvenFiveSource

theorem layer_order {q r k : ℕ} (qp : q.Prime) (q2 : q≠2) (rp : r.Prime) (ro : Odd r)
    (hit : q∣625^(r^(k+1))+1) (new : ¬q∣625^(r^k)+1) :
    orderOf (5:ZMod q)=8*r^(k+1) := by
  let : Fact q.Prime := ⟨qp⟩
  let : Fact r.Prime := ⟨rp⟩
  have kill : (-(625:ZMod q))^(r^(k+1))=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at z
    rw [(ro.pow).neg_pow];linear_combination -z
  have prev : (-(625:ZMod q))^(r^k)≠1 := by
    intro eq
    apply new
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [(ro.pow).neg_pow] at eq
    linear_combination -eq
  have ord := orderOf_eq_prime_pow prev kill
  have sign : orderOf (-1:ZMod q)=2 := by simp [orderOf_neg_one,ringChar.eq (ZMod q) q,q2]
  have cop : (orderOf (-1:ZMod q)).Coprime (orderOf (-(625:ZMod q))) := by
    rw [sign,ord];exact Nat.coprime_two_left.mpr ro.pow
  have both := (Commute.all (-1:ZMod q) (-625)).orderOf_mul_eq_mul_orderOf_of_coprime cop
  apply EvenFiveOrders.lift_order (5:ZMod q) 2
  rw [show (5:ZMod q)^(2^2)=625 by norm_num]
  simpa only [neg_mul_neg,one_mul,sign,ord] using both

theorem cofactor_unflagged {a b v : ℕ} (ap : 0<a) (bp : 0<b)
    (eqn : 625^a+1=(625^b+1)*v) : v%24=1 ∧ ¬UnitarySupplierParity.flagged v := by
  have p48 (x : ℕ) : 625^x ≡ 1 [MOD 48] := by simpa using (show 625 ≡ 1 [MOD 48] by decide).pow x
  have z48 := congrArg (fun k : ℕ => k%48) eqn
  change (625^a+1)%48=((625^b+1)*v)%48 at z48
  have add48 (x : ℕ) : (625^x+1)%48=2 := (p48 x).add_right 1
  rw [Nat.mul_mod,add48 a,add48 b] at z48
  have rem : v%24=1 := by omega
  have p5 (x : ℕ) (pos : 0<x) : 5∣625^x := (by decide : 5∣625).trans (dvd_pow_self 625 pos.ne')
  have rr := congrArg (fun k : ℕ => k%5) eqn
  change (625^a+1)%5=((625^b+1)*v)%5 at rr
  have add5 (x : ℕ) (pos : 0<x) : (625^x+1)%5=1 := (Nat.modEq_zero_iff_dvd.mpr (p5 x pos)).add_right 1
  rw [Nat.mul_mod,add5 a ap,add5 b bp] at rr
  have f5 := Nat.factorization_eq_zero_of_not_dvd (show ¬5∣v+1 by omega)
  have l := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=v+1) (k:=1) (Nat.succ_ne_zero v)).mp (by simp;omega)
  have u : ¬2≤(v+1).factorization 2 := fun bad => (show ¬4∣v+1 by omega)
    ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero v)).mpr bad)
  have f2 : (v+1).factorization 2=1 := by omega
  exact ⟨rem,by simp [UnitarySupplierParity.flagged,f2,f5]⟩

def dividesWithOrder (n d q : ℕ) : Prop :=
  q.Prime ∧ q∣1+5^n.factorization 5 ∧ q∣n ∧ orderOf (5:ZMod q)=8*d

theorem double_layer {n r k s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (rp : r.Prime) (dv : r^(k+1)∣n.factorization 5/4)
    (sp : s.Prime) (slo : 5<s) (sr : s%3=2)
    (bad : s∣625^(r^(k+1))+625^(r^k)+2) :
    ∃ p q : ℕ, p≠q ∧ dividesWithOrder n (r^(k+1)) p ∧ dividesWithOrder n (r^(k+1)) q := by
  let a := r^(k+1)
  let b := r^k
  have bp : 0<b := pow_pos rp.pos _
  have rp' := rp.two_le
  have ap : 0<a := pow_pos rp.pos _
  have ab : a=b*r := pow_succ .. 
  have rt : r∣n.factorization 5/4 := (show r∣a from ab ▸ dvd_mul_left ..).trans dv
  have ro := (Nat.odd_iff.mpr (by omega) : Odd (n.factorization 5/4)).of_dvd_nat rt
  have small : 625^b+1∣625^a+1 := by
    rw [ab,pow_mul]
    simpa only [one_pow] using ro.nat_add_dvd_pow_add_pow (625^b) 1
  obtain ⟨v,eqn⟩ := small
  have inc := index_component four dv
  change 625^a+1∣1+5^n.factorization 5 at inc
  have sq : Squarefree (1+5^n.factorization 5) := by rw [Nat.add_comm];exact squarefree_quinary h hs
  have cop := Nat.coprime_of_squarefree_mul (eqn ▸ sq.squarefree_of_dvd inc : Squarefree ((625^b+1)*v))
  have vd : v∣625^a+1 := eqn ▸ dvd_mul_left ..
  have den : 625^b+1∣625^a+1 := ⟨v,eqn⟩
  have vSeed := vd.trans inc
  have vb : 1<v := by
    have grow := Nat.pow_lt_pow_right (by decide : 1<625) (show b<a from ab ▸ (show b<b*r by nlinarith))
    by_contra! low
    have le := Nat.mul_le_mul_left (625^b+1) low
    rw [←eqn,mul_one] at le
    omega
  have two : 2∣625^b+1 := even_iff_two_dvd.mp (Odd.add_one ((by decide : Odd 625).pow))
  have rem := cofactor_unflagged ap bp eqn
  have sep {q : ℕ} (qp : q.Prime) (qv : q∣v) (qd : q∣625^b+1) : False :=
    qp.not_dvd_one (cop ▸ Nat.dvd_gcd qd qv)
  have bad2 : s∣(625^b+1)*(v+1) := by
    rw [Nat.mul_add,←eqn,Nat.mul_one]
    change s∣625^a+625^b+2 at bad
    rwa [show 625^a+1+(625^b+1)=625^a+625^b+2 by omega]
  have ns : ¬s∣625^b+1 := fun qd => by
    have res := (twenty_four h hs four sp (by omega) ((qd.trans den).trans inc)).1
    omega
  have sv := (sp.dvd_mul.mp bad2).resolve_left ns
  have vnp : ¬v.Prime := by
    intro vp
    have v2 : v≠2 := by omega
    have vm := (twenty_four h hs four vp v2 vSeed).2
    obtain ⟨hp,_,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hs
    obtain ⟨edge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 _) E
    exact rem.2 ((UnitarySupplierParity.source_criterion h hs vm (by omega)).mpr
      ⟨s,edge s sp (by omega) (by simp only [Finset.mem_singleton];omega) v vm sv,sr,sv⟩)
  obtain ⟨p,q,pp,qp,ne,pv,qv⟩ := squarefree_composite_pair vb (sq.squarefree_of_dvd vSeed) vnp
  have one {z : ℕ} (zp : z.Prime) (zv : z∣v) : dividesWithOrder n a z := by
    have z2 : z≠2 := fun eq => sep zp zv (eq ▸ two)
    have seed := zv.trans vSeed
    have mem := (twenty_four h hs four zp z2 seed).2
    have orig := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1)
    exact ⟨zp,seed,orig.2.1,layer_order zp z2 rp ro (zv.trans vd) (sep zp zv)⟩
  exact ⟨p,q,ne,one pp pv,one qp qv⟩
end FourEightSupplier
