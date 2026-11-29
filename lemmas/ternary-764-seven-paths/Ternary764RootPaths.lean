import Ternary764MarkedPaths
open Finset
namespace Ternary764

noncomputable def parent (S : Finset ℕ) (r : ℕ) : ℕ := by
  classical
  exact if h : ∃ q∈S, r∣q+1 then h.choose else r

theorem parent_of_edge {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) {q r : ℕ}
    (qm : q∈S) (rm : r∈S) (edge : r∣q+1) : parent S r=q := by
  classical
  have e : ∃ w∈S, r∣w+1 := ⟨q,qm,edge⟩
  unfold parent
  rw [dif_pos e]
  exact child_unique H e.choose_spec.1 qm (H.primes r rm).1 (H.primes r rm).2 e.choose_spec.2 edge

theorem parent_of_root {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) {q : ℕ}
    (qm : q∈S) (root : q∣B) : parent S q=q := by
  classical
  unfold parent
  apply dif_neg
  rintro ⟨u,um,edge⟩
  exact no_square H (H.primes q qm).1 (H.primes q qm).2 (Nat.mul_dvd_mul (root.trans (dvd_mul_right ..))
    (edge.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) um)))

theorem Path.first_mem {S : Finset ℕ} {n q r : ℕ} (p : Path S n q r) : q∈S := by
  cases p <;> assumption

theorem Path.ascend {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) {n q r : ℕ}
    (path : Path S n q r) : (parent S)^[n] r=q := by
  induction path with
  | nil _ => rfl
  | step qm _ edge rest ih =>
    rw [Function.iterate_succ_apply',ih]
    exact parent_of_edge H qm rest.first_mem edge

theorem distinct_root_paths {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) {i j q u r : ℕ}
    (qr : q∣B) (ur : u∣B) (p : Path S i q r) (s : Path S j u r) : q=u := by
  have fq : Function.IsFixedPt (parent S) q := parent_of_root H p.first_mem qr
  have fu : Function.IsFixedPt (parent S) u := parent_of_root H s.first_mem ur
  calc
    q = (parent S)^[j+i] r := by rw [Function.iterate_add_apply,p.ascend H,fq.iterate j]
    _ = (parent S)^[i+j] r := by rw [Nat.add_comm]
    _ = u := by rw [Function.iterate_add_apply,s.ascend H,fu.iterate i]

/-- Under the squarefree completion hypothesis, even the small multipliers have
the order-p property. Compare the stronger progression in @sobrien032 #62095
and the initial quotient-order observation in @Rexarrior's note #255275. -/
theorem quotient_factor_large {t p k q : ℕ} {S : Finset ℕ} (pp : p.Prime) (odd : Odd p)
    (H : Completion (binarySeed t p) k S) (qm : q∈(binarySeed t p / binarySeed t 1).primeFactors) :
    q∈S ∧ q∣binarySeed t p ∧ p<q := by
  obtain ⟨qp,qC,_⟩ := Nat.mem_primeFactors.mp qm
  let F := binarySeed t 1
  let B := binarySeed t p
  let A := 2^(8*2^t)
  have ff := odd.nat_add_dvd_pow_add_pow A 1
  rw [one_pow] at ff
  have beq : B=A^p+1 := by simp only [B,A,binarySeed,pow_mul]
  have feq : F=A+1 := by simp only [F,A,binarySeed,mul_one]
  have div : F∣B := feq ▸ beq ▸ ff
  have prod := Nat.div_mul_cancel div
  have qb : q∣B := qC.trans (prod ▸ dvd_mul_right ..)
  have pr := root_progression odd qp qb
  have eight : 8∣q-1 := (pow_dvd_pow 2 (by omega : 3≤t+4)).trans pr
  have big : 3<q := by have := qp.two_le;omega
  have memberQ := binary_member H qp big qb
  have notFixed : ¬q∣F := by
    intro qF
    have sq : q*q∣B := prod ▸ Nat.mul_dvd_mul qC qF
    exact no_square H qp big ((sq.trans (dvd_mul_right ..)).trans (dvd_mul_right ..))
  letI : Fact q.Prime := ⟨qp⟩
  have modB := (ZMod.natCast_eq_zero_iff (A^p+1) q).mpr (beq ▸ qb)
  push_cast at modB
  have minus : (A:ZMod q)^p = -1 := eq_neg_of_add_eq_zero_left modB
  have ne : -(A:ZMod q)≠1 := by
    intro z
    apply notFixed
    rw [feq,←ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination -z
  have nz : -(A:ZMod q)≠0 := by
    intro z
    have az := neg_eq_zero.mp z
    rw [az,zero_pow pp.ne_zero] at minus
    exact (by norm_num : (0:ZMod q)≠ -1) minus
  letI : Fact p.Prime := ⟨pp⟩
  have ord : orderOf (-(A:ZMod q))=p := orderOf_eq_prime (by rw [odd.neg_pow,minus,neg_neg]) ne
  have pd : p∣q-1 := ord ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)
  exact ⟨memberQ,qb,by have := Nat.le_of_dvd (by omega : 0<q-1) pd;omega⟩
end Ternary764
