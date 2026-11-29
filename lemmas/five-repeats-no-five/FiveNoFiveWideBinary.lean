import FiveIndexWideObstructions
import FiveIndexWideGrid1
import FiveIndexWideGrid2
import FiveIndexWideGrid3
import FiveIndexWideGrid4
import FiveIndexWideGrid5
import FiveIndexWideGrid6
import FiveIndexWideGrid7
import FiveIndexWideGrid8
import FiveIndexWideGrid9
import FiveIndexWideGrid10
namespace FiveNoFive
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
theorem wide_binary_source {n q : ℕ} {S : Finset ℕ} (D : Data n S) (qp : q.Prime) (q2 : q≠2)
    (cut : q≤100000) (hit : q∣2^(padicValNat 2 n)+1) : q=3 ∨ q=43 ∨ q=11923 := by
  by_cases h3 : q=3
  · exact Or.inl h3
  by_cases h43 : q=43
  · exact Or.inr (Or.inl h43)
  obtain ⟨p,t,pp,pa,large,tp,eq,dv⟩ := wide_order_witness D qp q2 h3 h43 (by omega) hit
  have r := index_one_mod_six D pp pa
  let j := p/6
  have idx : p=6*j+1 := by dsimp [j]; omega
  have low : 257≤j := by omega
  have mul := Nat.mul_le_mul_left (6*t) large
  have upper : t≤10 := by omega
  have smallP : 7*p<2^18 := by
    have lowT := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 6 tp)
    simp only [Nat.mul_one] at lowT
    omega
  apply Or.inr (Or.inr ?_)
  apply wide_only D (to_n qp q2 (hit.trans (seed D))) pa
  have split : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨rule,ok⟩ := wideGrid1 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok
  · obtain ⟨rule,ok⟩ := wideGrid2 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok
  · obtain ⟨rule,ok⟩ := wideGrid3 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok
  · obtain ⟨rule,ok⟩ := wideGrid4 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok
  · obtain ⟨rule,ok⟩ := wideGrid5 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok
  · obtain ⟨rule,ok⟩ := wideGrid6 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok
  · obtain ⟨rule,ok⟩ := wideGrid7 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok
  · obtain ⟨rule,ok⟩ := wideGrid8 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok
  · obtain ⟨rule,ok⟩ := wideGrid9 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok
  · obtain ⟨rule,ok⟩ := wideGrid10 j low (by omega)
    exact wide_row_sound idx eq pp qp smallP dv ok

theorem wide_binary_source_of_two {n q : ℕ} {S : Finset ℕ} (D : Data n S) (qp : q.Prime) (q2 : q≠2)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e : n.factorization 11=2) (cut : q≤100000)
    (hit : q∣2^(padicValNat 2 n)+1) : q=3 ∨ q=43 := by
  rcases wide_binary_source D qp q2 cut hit with h|h|rfl
  · exact Or.inl h
  · exact Or.inr h
  have dn := to_n qp q2 (hit.trans (seed D))
  have m : 11923∈ordinary n S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,dn,D.perfect.2.ne'⟩,q2,outside_actual D (by decide)⟩
  have only := ((second_supplier_is_373 D big h13 e).2.2 11923 m).mp (by decide)
  omega
end FiveNoFive
