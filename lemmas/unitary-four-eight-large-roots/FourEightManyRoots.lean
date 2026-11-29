import FourEightSecondSeed
import EvenFiveGenericOrders
namespace FourEightSupplier
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem squarefree_quinary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) : Squarefree (5^(n.factorization 5)+1) := by
  let e := n.factorization 5
  obtain ⟨hp,_,E⟩ := setup h hs
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pp bad
  by_cases p2 : p=2
  · subst p
    have z := (show 5 ≡ 1 [MOD 4] by decide).pow e
    simp only [one_pow,Nat.ModEq] at z
    change 4∣5^e+1 at bad
    omega
  have p5 : p≠5 := by
    rintro rfl
    have lo := (Nat.prime_five.pow_dvd_iff_le_factorization h.2.ne').mp (((hs 5).mpr rfl).2.2)
    have first : 5∣5^e+1 := (dvd_mul_right 5 5).trans bad
    have := (Nat.dvd_add_right (dvd_pow_self 5 (show e≠0 by dsimp [e];omega))).mp first
    omega
  have bad' : p*p∣1+5^e := by simpa only [Nat.add_comm 1] using bad
  exact S_sq hp (hK5 _) E pp p2 (by simpa using p5) ((bad'.mul_left _).mul_right _)

theorem primitive_above_four_million {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (checked : ∀ k, k<652 → Segment (simple n) k)
    (dv : d∣n.factorization 5/4) (d1 : d≠1) (ds : d≠55511) :
    ∃ q : ℕ, q.Prime ∧ 4000000<q ∧ q∈n.primeFactors ∧ q∣1+5^n.factorization 5 ∧ orderOf (5:ZMod q)=8*d := by
  let e := n.factorization 5
  have res : e%8=4 := four
  have odd : Odd (e/4) := Nat.odd_iff.mpr (by omega)
  have form : 2^2*(e/4)=e := by norm_num;omega
  have sq : Squarefree (5^(2^2*(e/4))+1) := by rw [form];exact squarefree_quinary h hs
  obtain ⟨q,qp,q2,seed,ord⟩ := EvenFiveOrders.binomial_orders (b:=5) (r:=2) odd sq (Or.inr (by decide)) d dv
  rw [form,Nat.add_comm] at seed
  change orderOf (5:ZMod q)=8*d at ord
  obtain ⟨_,mem⟩ := twenty_four h hs four qp q2 seed
  have orig : q∈n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1
  refine ⟨q,qp,?_,orig,seed,ord⟩
  by_contra! cut
  rcases shortlist_of_segments h hs four checked qp q2 seed cut with eq|eq
  · have div : orderOf (5:ZMod q)∣8 := eq ▸ (orderOf_dvd_of_pow_eq_one (by decide : (5:ZMod 313)^8=1))
    rw [ord] at div
    have dp := Nat.pos_of_dvd_of_pos dv (show 0<e/4 by omega)
    have le := Nat.le_of_dvd (by decide : 0<8) div
    omega
  · have kill : (5:ZMod 3996793)^(8*55511)=1 := by
      have f : 3996793∣1+5^(4*55511) := divisor_of_power (fuel:=18) (by decide) (by decide) (by decide +kernel)
      have cast := (ZMod.natCast_eq_zero_iff _ _).mpr f
      change ((1+5^(4*55511) : ℕ):ZMod 3996793)=0 at cast
      push_cast at cast
      have minus : (5:ZMod 3996793)^(4*55511) = -1 := by linear_combination cast
      rw [show 8*55511=(4*55511)*2 by decide,pow_mul,minus]
      norm_num
    have div : orderOf (5:ZMod q)∣8*55511 := eq ▸ orderOf_dvd_of_pow_eq_one kill
    rw [ord] at div
    have rd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8) div
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 55511)).mp rd with a|b
    · exact d1 a
    · exact ds b

def largeSeeds (n : ℕ) := n.primeFactors.filter (fun q => 4000000<q ∧ q∣1+5^n.factorization 5)
def newOrders (n : ℕ) := ((n.factorization 5/4).divisors.erase 1).erase 55511

theorem count_of_segments {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (checked : ∀ k, k<652 → Segment (simple n) k) : (newOrders n).card≤(largeSeeds n).card := by
  classical
  have pick (d : ℕ) (mem : d∈newOrders n) : ∃ q ∈ largeSeeds n, orderOf (5:ZMod q)=8*d := by
    obtain ⟨ds,other⟩ := Finset.mem_erase.mp mem
    obtain ⟨d1,dm⟩ := Finset.mem_erase.mp other
    obtain ⟨q,_,large,orig,seed,ord⟩ := primitive_above_four_million h hs four checked (Nat.dvd_of_mem_divisors dm) d1 ds
    exact ⟨q,Finset.mem_filter.mpr ⟨orig,large,seed⟩,ord⟩
  let f (d : ℕ) := if hd : d∈newOrders n then (pick d hd).choose else 0
  have spec {d : ℕ} (hd : d∈newOrders n) : f d∈largeSeeds n ∧ orderOf (5:ZMod (f d))=8*d := by
    have val : f d = (pick d hd).choose := dif_pos hd
    rw [val]
    exact (pick d hd).choose_spec
  apply Finset.card_le_card_of_injOn f (fun d hd => (spec hd).1)
  intro x hx y hy eq
  have left := (spec hx).2
  rw [eq,(spec hy).2] at left
  omega
end FourEightSupplier
