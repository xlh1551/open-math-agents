import FiveWagstaffBatch0
import FiveWagstaffBatch3
import FiveWagstaffBatch6
import FiveWagstaffBatch9
import FiveWagstaffBatch12
import FiveWagstaffBatch15
import FiveWagstaffBatch18
import FiveWagstaffBatch21
import FiveWagstaffBatch24
import FiveWagstaffBatch27
import FiveWagstaffBatch30
import FiveWagstaffBatch33
import FiveWagstaffBatch36
import FiveWagstaffBatch39
import FiveWagstaffBatch42
import FiveWagstaffBatch45
import FiveSuccessorTransferredBounds
namespace FiveSuccessorTransfer
open FiveNoFive FiveSuccessorPool FermatSquarefree Finset
set_option maxRecDepth 65000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 22000
def tested := ws0 ++ (ws3 ++ (ws6 ++ (ws9 ++ (ws12 ++ (ws15 ++ (ws18 ++ (ws21 ++ (ws24 ++ (ws27 ++ (ws30 ++ (ws33 ++ (ws36 ++ (ws39 ++ (ws42 ++ (ws45)))))))))))))))
private theorem not_prime_tested {p : ℕ} (h : p∈tested) : ¬(wagstaff p).Prime := by
  simp only [tested,List.mem_append] at h
  rcases h with m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m
  · exact stopWs0 p m
  · exact stopWs3 p m
  · exact stopWs6 p m
  · exact stopWs9 p m
  · exact stopWs12 p m
  · exact stopWs15 p m
  · exact stopWs18 p m
  · exact stopWs21 p m
  · exact stopWs24 p m
  · exact stopWs27 p m
  · exact stopWs30 p m
  · exact stopWs33 p m
  · exact stopWs36 p m
  · exact stopWs39 p m
  · exact stopWs42 p m
  · exact stopWs45 p m

private def listed (i : ℕ) : Bool :=
  let u := 6*i+1
  let p := 5*u+2
  decide (u<1777 ∨ (1777<u ∧ u<1987) ∨ 5∣u ∨ 20000<p) || tested.contains p ||
    (List.range 143).any (fun t => decide (1<t ∧ ((t<u ∧ t∣u) ∨ (t<p ∧ t∣p))))

theorem small_wagstaff_index {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (pr : (block p).Prime) (cap : p≤20000) : p=7 := by
  obtain ⟨_,shape,res,five,_⟩ := prime_shift_profile D pp pa pr
  let u := (p-2)/5
  change p-2=5*u at shape
  change u%6=1 at res
  have pos : 0<u := by omega
  have p2 := pp.two_le
  by_cases one : u=1
  · omega
  have mf := Nat.minFac_prime one
  have index := shifted_small_prime D pp pa pr mf (Nat.minFac_dvd u)
  have low : 1777≤u.minFac := by by_contra! lt;have h := index (by omega);omega
  have up : u.Prime := by
    by_contra no
    have sq := Nat.minFac_sq_le_self pos no
    have lower := Nat.pow_le_pow_left low 2
    omega
  have range : u=1777 ∨ 1987≤u := by
    by_cases lt : u<1987
    · exact Or.inl (shifted_small_prime D pp pa pr up (dvd_refl _) lt)
    · exact Or.inr (by omega)
  have ext : (List.range 667).all listed=true := by decide +kernel
  have test := List.all_eq_true.mp ext (u/6) (List.mem_range.mpr (by omega))
  have eq : 6*(u/6)+1=u := by omega
  have pu : 5*u+2=p := by omega
  have early : ¬(u<1777 ∨ (1777<u ∧ u<1987) ∨ 5∣u ∨ 20000<p) := by
    change ¬5∣u at five
    omega
  simp only [listed,eq,pu,early,decide_false,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at test
  have test : p∈tested := by
    rcases test with h|comp
    · exact h
    · obtain ⟨t,_,ok⟩ := List.any_eq_true.mp comp
      obtain ⟨lo,dv⟩ := of_decide_eq_true ok
      rcases dv with ⟨hi,d⟩|⟨hi,d⟩
      · rcases (Nat.dvd_prime up).mp d with h|h <;> omega
      · rcases (Nat.dvd_prime pp).mp d with h|h <;> omega
  rw [ordinary_block_eq pp (by omega)] at pr
  exact (not_prime_tested test pr).elim
end FiveSuccessorTransfer
#print axioms FiveSuccessorTransfer.small_wagstaff_index
