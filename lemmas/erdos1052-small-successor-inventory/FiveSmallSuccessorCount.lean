import FiveSuccessorSmallShape
import FiveCompositeOrdersLarge
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FiveSuccessorTransfer FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000

noncomputable def smallSuccessors (p : ℕ) := ((block p+1).primeFactors.erase 2 |>.erase 11).filter (·≤1000000000)

/-- The small odd prime divisors of R+1 other than 11 each use a different
prime divisor of the normalized shift. -/
theorem small_order_injection {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (pr : (block p).Prime) :
    ∃ f : ℕ → ℕ, Set.InjOn f (smallSuccessors p) ∧ (∀q∈smallSuccessors p,
      f q∈((p-2)/5).primeFactors ∧ (orderOf (-2:ZMod q)=f q ∨ orderOf (-2:ZMod q)=5*f q)) := by
  classical
  let u := (p-2)/5
  let U := smallSuccessors p
  obtain ⟨_,_,res,five,_⟩ := prime_shift_profile D pp pa pr
  change u%6=1 at res
  have od : Odd u := Nat.odd_iff.mpr (by omega)
  have cop : u.Coprime 30 :=
    ((Nat.coprime_two_right.mpr od).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬3∣u by omega)).symm).mul_right (Nat.prime_five.coprime_iff_not_dvd.mpr five).symm
  have info (q : ℕ) (m : q∈U) : q∈ordinary n S ∧ ∃d∈u.primeFactors,
      orderOf (-2:ZMod q)=d ∨ orderOf (-2:ZMod q)=5*d := by
    obtain ⟨m,cap⟩:=mem_filter.mp m
    obtain ⟨n11,m⟩:=mem_erase.mp m
    obtain ⟨n2,m⟩:=mem_erase.mp m
    obtain ⟨qp,qr,_⟩:=Nat.mem_primeFactors.mp m
    rcases successor_split D pp pa pr qp qr with h|h|⟨om,d,dv,hi,dis⟩
    · exact (n2 h).elim
    · exact (n11 h).elim
    have prime : d.Prime := by
      by_contra comp
      exact (Nat.not_lt.mpr cap) (composite_orders_large D big h13 pp pa pr dv hi comp om dis)
    exact ⟨om,d,Nat.mem_primeFactors.mpr ⟨prime,dv,by omega⟩,dis⟩
  let f (q : ℕ) := if m : q∈U then (info q m).2.choose else 0
  have spec (q : ℕ) (m : q∈U) : f q∈u.primeFactors ∧ (orderOf (-2:ZMod q)=f q ∨ orderOf (-2:ZMod q)=5*f q) := by
    simpa only [f,dif_pos m] using (info q m).2.choose_spec
  refine ⟨f,?_,spec⟩
  intro q qm r rm eq
  have sq:=spec q qm
  have sr:=spec r rm
  rw [←eq] at sr
  obtain ⟨dp,dv,_⟩ := Nat.mem_primeFactors.mp sq.1
  let T : Finset ℕ := {q,r}
  have membership (z : ℕ) (mem : z∈T) : z∈ordinary n S ∧ (orderOf (-2:ZMod z)=f q ∨ orderOf (-2:ZMod z)=5*f q) := by
    rcases mem_insert.mp mem with h|h
    · subst z;exact ⟨(info q qm).1,sq.2⟩
    · obtain rfl:=mem_singleton.mp h;exact ⟨(info _ rm).1,sr.2⟩
  have allsmall : large T billionThreshold=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z m
    obtain ⟨zm,gt⟩:=mem_filter.mp m
    rcases mem_insert.mp zm with h|h
    · subst z;exact (Nat.not_lt.mpr (mem_filter.mp qm).2) gt
    · obtain rfl:=mem_singleton.mp h;exact (Nat.not_lt.mpr (mem_filter.mp rm).2) gt
  have count:=one_exception D big h13 dp.one_lt (cop.of_dvd_left dv) (od.of_dvd_nat dv) T membership
  rw [allsmall,card_empty,zero_add] at count
  exact card_le_one.mp count q (by simp [T]) r (by simp [T])

theorem small_successor_count {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (pr : (block p).Prime) :
    (((block p+1).primeFactors.erase 2 |>.erase 11).filter (·≤1000000000)).card≤((p-2)/5).primeFactors.card := by
  classical
  obtain ⟨f,inj,spec⟩:=small_order_injection D big h13 pp pa pr
  exact card_le_card_of_injOn f (fun q m => (spec q m).1) inj
end FiveOrderSeparation
#print axioms FiveOrderSeparation.small_order_injection
#print axioms FiveOrderSeparation.small_successor_count
