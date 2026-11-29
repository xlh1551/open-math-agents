import FiveNoFiveBillionBound
namespace FiveNoFive
open Finset

def gridExceptions : List ℕ := [786433,147457,3391489,7815169,8159233,14155777,493879297,
  2752513,4816897,147849217,497221633,983826433,2654209,291495937,22265857,330301441]

theorem forbidden_billion_exceptions {n q : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (bad : q∈gridExceptions) (oq : q∈ordinary n S) : False := by
  obtain ⟨mem,two,ns⟩ := mem_filter.mp oq
  obtain ⟨qp,qn,_⟩ := Nat.mem_primeFactors.mp mem
  have child {r : ℕ} (rp : r.Prime) (r2 : r≠2) (rd : r∣q+1) : r∣n :=
    ordinary_successor D qp two ns qn rp r2 rd
  have stop {r : ℕ} (rp : r.Prime) (r2 : r≠2) (outsideR : outside r) (mr : r%3=2) (rd : r∣q+1) : False :=
    bad_residue D rp r2 mr (outside_actual D outsideR) (child rp r2 rd)
  have seven (rd : 7∣q+1) (ne : q≠13) : False := by
    apply ne (unique_parent_of_seven D h13 mem ?_)
    simpa only [simple D qp two qn ns,pow_one,Nat.add_comm 1] using rd
  have five (rd : 5∣q+1) : False := D.noFive (child Nat.prime_five (by decide) rd)
  simp only [gridExceptions,List.mem_cons,List.not_mem_nil,or_false] at bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stop (r:=35747) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact stop (r:=4337) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact five (by decide)
  · exact five (by decide)
  · have cp : Nat.Prime 4079617 := by norm_num1
    have cn := child cp (by decide) (by decide)
    exact bad_residue D (by norm_num1 : Nat.Prime 257) (by decide) (by decide) (outside_actual D (by decide))
      (ordinary_successor D cp (by decide) (outside_actual D (by decide)) cn (by norm_num1) (by decide) (by decide))
  · exact seven (by decide) (by decide)
  · exact stop (r:=34913) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · have cp : Nat.Prime 1376257 := by norm_num1
    have cn := child cp (by decide) (by decide)
    have ap : Nat.Prime 1231 := by norm_num1
    have an := ordinary_successor D cp (by decide) (outside_actual D (by decide)) cn ap (by decide) (by decide)
    have am := Nat.mem_primeFactors.mpr ⟨ap,an,D.perfect.2.ne'⟩
    apply (by decide : (1231:ℕ)≠13) (unique_parent_of_seven D h13 am ?_)
    rw [simple D ap (by decide) an (outside_actual D (by decide)),pow_one]
    decide
  · have cp : Nat.Prime 349 := by norm_num1
    exact D.noFive (ordinary_successor D cp (by decide) (outside_actual D (by decide))
      (child cp (by decide) (by decide)) Nat.prime_five (by decide) (by decide))
  · exact stop (r:=233) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact seven (by decide) (by decide)
  · exact stop (r:=173) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact five (by decide)
  · exact (by decide : (41:ℕ)≠291495937) ((Nat.prime_dvd_prime_iff_eq (by norm_num1 : Nat.Prime 41) qp).mp (by decide))
  · exact stop (r:=647) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact stop (r:=251) (by norm_num1) (by decide) (by decide) (by decide) (by decide)

end FiveNoFive
#print axioms FiveNoFive.forbidden_billion_exceptions
