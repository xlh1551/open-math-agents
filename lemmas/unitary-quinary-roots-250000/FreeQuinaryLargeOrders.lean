import FreeQuinaryShortlist
import FourEightUnrestrictedCount
namespace FourEightSupplier
open EvenFiveSource

def smallOrders : List ℕ := [463,503,883,2539]

private theorem small_order_data {q : ℕ} (qp : q.Prime) (q2 : q≠2) (q313 : q≠313)
    (mem : q∈freeCandidates) : ∃ r∈smallOrders, orderOf (5:ZMod q)=8*r := by
  simp only [freeCandidates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|rfl|rfl|rfl|rfl
  · exact (q313 eq).elim
  all_goals
    first | refine ⟨463,by decide,?_⟩; apply prime_piece_order (by norm_num) (by decide) qp q2 q313; rw [show (625:ℕ)=5^4 by decide,←pow_mul,Nat.add_comm]; exact divisor_of_power (fuel:=16) (by decide) (by decide) (by decide +kernel)
          | refine ⟨503,by decide,?_⟩; apply prime_piece_order (by norm_num) (by decide) qp q2 q313; rw [show (625:ℕ)=5^4 by decide,←pow_mul,Nat.add_comm]; exact divisor_of_power (fuel:=16) (by decide) (by decide) (by decide +kernel)
          | refine ⟨883,by decide,?_⟩; apply prime_piece_order (by norm_num) (by decide) qp q2 q313; rw [show (625:ℕ)=5^4 by decide,←pow_mul,Nat.add_comm]; exact divisor_of_power (fuel:=16) (by decide) (by decide) (by decide +kernel)
          | refine ⟨2539,by decide,?_⟩; apply prime_piece_order (by norm_num) (by decide) qp q2 q313; rw [show (625:ℕ)=5^4 by decide,←pow_mul,Nat.add_comm]; exact divisor_of_power (fuel:=16) (by decide) (by decide) (by decide +kernel)

theorem prime_above_250000 {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (dv : d∣n.factorization 5/4) (high : 8≤d) :
    ∃ q : ℕ, q.Prime ∧ 250000<q ∧ q∣625^d+1 := by
  classical
  let x := 625^d+1
  let T := ({2,313,11113,12073,21193,60937} : Finset ℕ)
  have incl := index_component four dv
  have sq : Squarefree x := (show Squarefree (1+5^n.factorization 5) by
    rw [Nat.add_comm];exact squarefree_quinary h hs).squarefree_of_dvd incl
  by_contra! no
  have subset : x.primeFactors ⊆ T := by
    intro q mem
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
    by_cases eq : q=2
    · subst q;decide
    have cut : q≤250000 := by by_contra! big;exact no _ qp big qd
    have li := unrestricted_shortlist h hs four qp eq (qd.trans incl) cut
    simpa only [freeCandidates,List.mem_cons,List.not_mem_nil,or_false,T,
      Finset.mem_insert,Finset.mem_singleton,eq,false_or] using li
  have div := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) subset
  rw [Nat.prod_primeFactors_of_squarefree sq] at div
  have upper := Nat.le_of_dvd (by decide : 0<∏p∈T,p) div
  have cap : (∏p∈T,p)<625^8 := by decide
  have low := Nat.pow_le_pow_right (by decide : 0<625) high
  change 625^d+1≤_ at upper
  omega

theorem unconditional_large_order {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (dv : d∣n.factorization 5/4) (ne : d≠1) :
    ∃ q : ℕ, 250000<q ∧ dividesWithOrder n d q := by
  have odd : Odd (n.factorization 5/4) := Nat.odd_iff.mpr (by omega)
  have form : 2^2*(n.factorization 5/4)=n.factorization 5 := by norm_num;omega
  have sq : Squarefree (5^(2^2*(n.factorization 5/4))+1) := by rw [form];exact squarefree_quinary h hs
  by_cases small : d∈smallOrders
  · have test : smallOrders.all (fun r => decide (r.Prime ∧ 8≤r))=true := by
      norm_num [smallOrders,List.all_cons]
    obtain ⟨dp,high⟩ := of_decide_eq_true (List.all_eq_true.mp test d small)
    obtain ⟨q,qp,big,qd⟩ := prime_above_250000 h hs four dv high
    have ord := prime_piece_order dp (odd.of_dvd_nat dv) qp (by omega) (by omega) qd
    have seed := qd.trans (index_component four dv)
    have orig := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp (twenty_four h hs four qp (by omega) seed).2).1)
    exact ⟨q,big,qp,seed,orig.2.1,ord⟩
  obtain ⟨q,qp,q2,sd,ord⟩ := EvenFiveOrders.binomial_orders (b:=5) (r:=2) odd sq (Or.inr (by decide)) d dv
  rw [form,Nat.add_comm] at sd
  change orderOf (5:ZMod q)=8*d at ord
  have orig := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp (twenty_four h hs four qp q2 sd).2).1)
  refine ⟨q,?_,qp,sd,orig.2.1,ord⟩
  by_contra! cut
  have mem := unrestricted_shortlist h hs four qp q2 sd cut
  by_cases eq : q=313
  · subst q
    have v := orderOf_dvd_of_pow_eq_one (by decide : (5:ZMod 313)^8=1)
    rw [ord] at v
    have le := Nat.le_of_dvd (by decide : 0<8) v
    have pos := Nat.pos_of_dvd_of_pos dv (show 0<n.factorization 5/4 by omega)
    omega
  obtain ⟨r,rm,ro⟩ := small_order_data qp q2 eq mem
  have same : r=d := by omega
  exact small (same ▸ rm)
end FourEightSupplier
