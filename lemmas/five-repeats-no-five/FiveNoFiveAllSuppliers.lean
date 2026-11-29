import FiveNoFiveSourceProduct

namespace FiveNoFive
open Finset

private theorem support_small {n q : ℕ} {S : Finset ℕ} (D : Data n S) (qm : q∈S) : q ≤ 79 := by
  rcases D.shape with h|h <;> rw [h] at qm <;> simp only [mem_insert,mem_singleton] at qm <;> omega

private theorem lift_dyadic {a b : ℕ} (dv : b∣a) (exclude : ∀ u, Odd u → a ≠ b*u) : 2*b∣a := by
  obtain ⟨u,eq⟩ := dv
  by_cases h : 2 ∣ u
  · obtain ⟨v,hv⟩ := h
    exact ⟨v,by rw [eq,hv]; ring⟩
  · exact (exclude u (Nat.not_even_iff_odd.mp (fun he => h (even_iff_two_dvd.mp he))) eq).elim

/-- Once four divides the exponent of 11 the known forbidden dyadic
layers apply to both supports. -/
theorem high_eleven_of_four {n : ℕ} {S : Finset ℕ} (D : Data n S) (four : 4 ∣ n.factorization 11) :
    2048 ∣ n.factorization 11 := by
  have pm : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have h2 := four
  have h3 : 8 ∣ n.factorization 11 := lift_dyadic h2 (level11_2 D pm)
  have h4 : 16 ∣ n.factorization 11 := lift_dyadic h3 (level11_3 D pm)
  have h5 : 32 ∣ n.factorization 11 := lift_dyadic h4 (level11_4 D pm)
  have h6 : 64 ∣ n.factorization 11 := lift_dyadic h5 (level11_5 D pm)
  have h7 : 128 ∣ n.factorization 11 := lift_dyadic h6 (newLevel11x6 D pm)
  have h8 : 256 ∣ n.factorization 11 := lift_dyadic h7 (level11_7 D pm)
  have h9 : 512 ∣ n.factorization 11 := lift_dyadic h8 (extra11_8 D pm)
  have h10 : 1024 ∣ n.factorization 11 := lift_dyadic h9 (newLevel11x9 D pm)
  have h11 : 2048 ∣ n.factorization 11 := lift_dyadic h10 (newLevel11x10 D pm)
  exact h11

private theorem order11_at (q k : ℕ) (pos : 0<k) (endPower : (11:ZMod q)^k=1)
    (earlier : ∀j : Fin k, 0<j.val → (11:ZMod q)^j.val≠1) : orderOf (11:ZMod q)=k :=
  orderOf_eq_iff pos |>.mpr ⟨endPower,fun j hj => earlier ⟨j,hj⟩⟩

private theorem eleven_shift_order {e q : ℕ} (qp : q.Prime) (q2 : q≠2) (hit : q∣1+11^e) :
    orderOf (11:ZMod q) ∣ 2*e ∧ ¬orderOf (11:ZMod q) ∣ e := by
  let : Fact q.Prime := ⟨qp⟩
  have cast := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at cast
  have neg : (11 : ZMod q)^e = -1 := by linear_combination cast
  constructor
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm, pow_mul, neg]
    norm_num
  · intro dv
    have pow := orderOf_dvd_iff_pow_eq_one.mp dv
    rw [neg] at pow
    have two : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -pow
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp two))

theorem eleven_misses_support {n q : ℕ} {S : Finset ℕ} (D : Data n S) (qm : q∈S) :
    ¬q ∣ 1+11^n.factorization 11 := by
  intro hit
  obtain ⟨qp,q2,_⟩ := (D.repeated q).mp qm
  have m11 : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have ev := all_repeated_even D m11
  by_cases four : 4 ∣ n.factorization 11
  · have high := dvd_trans (by decide : 512∣2048) (high_eleven_of_four D four)
    have lo := repeated_shift_gap qp q2 high hit
    have hi := support_small D qm
    omega
  · have mod4 := repeated_shift_source D m11 qp q2 hit
    have ord := eleven_shift_order qp q2 hit
    have cases : q=17 ∨ q=41 ∨ q=53 := by
      rcases D.shape with h|h <;> rw [h] at qm <;> simp only [mem_insert,mem_singleton] at qm <;> omega
    rcases cases with rfl|rfl|rfl
    · rw [order11_at 17 16 (by decide) (by decide +kernel) (by decide +kernel)] at ord
      omega
    · rw [order11_at 41 40 (by decide) (by decide +kernel) (by decide +kernel)] at ord
      omega
    · rw [order11_at 53 26 (by decide) (by decide +kernel) (by decide +kernel)] at ord
      omega

/-- With 13 present or in the 53-support, no repeated prime supplies
another repeated prime. The possible 17-to-41 edge is absent here. -/
theorem repeated_misses_support {n p q : ℕ} {S : Finset ℕ} (D : Data n S)
    (mode : 13∣n ∨ S={11,17,19,53,79}) (pm : p∈S) (qm : q∈S) :
    ¬q∣1+p^n.factorization p := by
  intro hit
  obtain ⟨qp,q2,_⟩ := (D.repeated q).mp qm
  have hi := support_small D qm
  have cases : p=11 ∨ p=17 ∨ p=19 ∨ p=41 ∨ p=53 ∨ p=79 := by
    rcases D.shape with h|h <;> rw [h] at pm <;> simp only [mem_insert,mem_singleton] at pm <;> tauto
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact eleven_misses_support D qm hit
  · rcases mode with h13|shape
    · have lo := repeated_shift_gap qp q2 (exp17_512 D h13 pm) hit
      omega
    · have div := shift_order (j:=2) qp q2 (exp17 D pm) hit
      change 8∣q-1 at div
      have eq : q=17 := by rw [shape] at qm; simp only [mem_insert,mem_singleton] at qm; omega
      subst q
      have ep := (by norm_num1 : Nat.Prime 17).factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_repeated D pm))
      have pow := dvd_pow_self 17 ep.ne'
      have bad : 17 ∣ 1 := (Nat.dvd_add_iff_left pow).mpr hit
      exact (by decide : ¬17 ∣ 1) bad
  · have high := dvd_trans (by decide : 512 ∣ 8192) (raisedExp19 D pm)
    have lo := repeated_shift_gap qp q2 high hit
    omega
  · have high := dvd_trans (by decide : 512 ∣ 8192) (raisedExp41 D pm)
    have lo := repeated_shift_gap qp q2 high hit
    omega
  · have high := dvd_trans (by decide : 512 ∣ 8192) (raisedExp53 D pm)
    have lo := repeated_shift_gap qp q2 high hit
    omega
  · have high := dvd_trans (by decide : 512 ∣ 4096) (raisedExp79 D pm)
    have lo := repeated_shift_gap qp q2 high hit
    omega

theorem all_repeated_ordinary_supply {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (mode : 13∣n ∨ S={11,17,19,53,79}) (qm : q∈S) :
    ∑p∈ordinary n S,(p+1).factorization q = n.factorization q := by
  obtain ⟨qp,q2,_⟩ := (D.repeated q).mp qm
  rw [← valuation_sum D qp q2]
  calc ∑p∈ordinary n S,(p+1).factorization q = ∑p∈ordinary n S,value n p q := by
         apply sum_congr rfl
         intro p mem
         obtain ⟨inside,p2,ns⟩ := mem_filter.mp mem
         rw [value,simple D (Nat.prime_of_mem_primeFactors inside) p2 (Nat.dvd_of_mem_primeFactors inside) ns,pow_one,add_comm]
       _ = ∑p∈n.primeFactors,value n p q := by
         apply sum_subset (filter_subset _ _)
         intro p mem outside
         apply Nat.factorization_eq_zero_of_not_dvd
         by_cases p2 : p=2
         · subst p
           rw [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1]
           exact repeated_avoids_seed D qm
         · have ps : p∈S := by by_contra ns; exact outside (mem_filter.mpr ⟨mem,p2,ns⟩)
           exact repeated_misses_support D mode ps qm

theorem source_product_squarefree_general {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (mode : 13∣n ∨ S={11,17,19,53,79}) : Squarefree (sourceProduct n S) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q qp sq
  have hit := (dvd_mul_right q q).trans sq
  have q2 : q≠2 := by
    rintro rfl
    have pos : 0 < specialProduct n S := Finset.prod_pos fun _ _ => by positivity
    exact Nat.not_dvd_ordCompl Nat.prime_two pos.ne' hit
  have qm := (D.repeated q).mpr ⟨qp,q2,by simpa only [pow_two] using sq.trans (source_product_dvd D)⟩
  obtain ⟨p,pm,dv⟩ := qp.prime.exists_mem_finset_dvd (hit.trans (Nat.ordCompl_dvd (specialProduct n S) 2))
  rcases mem_insert.mp pm with rfl|ps
  · exact repeated_avoids_seed D qm (by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using dv)
  · exact repeated_misses_support D mode ps qm dv

end FiveNoFive
#print axioms FiveNoFive.source_product_squarefree_general
