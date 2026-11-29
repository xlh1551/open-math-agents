import FreeQuinaryLargeOrders
namespace FourEightSupplier

theorem factor_246049690152529 : Nat.Prime 246049690152529 := by
  let F : List (ℕ×ℕ) := [(2,4),(3,2),(37,1),(2381,1),(2539,1),(7639,1)]
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=48) (fs:=F) (by decide) (by decide)
  · intro u mem
    simp only [F,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

theorem exclude_2539 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4) :
    ¬2539∣n.factorization 5/4 := by
  intro dv
  have inc := index_component four dv
  rw [show (625:ℕ)=5^4 by decide,←pow_mul,Nat.add_comm] at inc
  have C := freeRules h hs four
  have f : 246049690152529∣1+5^(4*2539) := divisor_of_power (fuel:=14) (by decide) (by decide) (by decide +kernel)
  have g : 60937∣1+5^(4*2539) := divisor_of_power (fuel:=14) (by decide) (by decide) (by decide +kernel)
  have p := C.root factor_246049690152529 (by decide) (by decide) (f.trans inc)
  have q := C.root (by norm_num : Nat.Prime 60937) (by decide) (by decide) (g.trans inc)
  have t := C.child q (by norm_num : Nat.Prime 30469) (by decide) (by decide) (by decide)
  exact (by decide : 246049690152529≠30469) (C.unique p t (by norm_num : Nat.Prime 11)
    (by decide) (by decide) (by decide) (by decide))

theorem four_small_prime_possibilities {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (qp : q.Prime) (q2 : q≠2) (sd : q∣1+5^n.factorization 5) (cut : q≤250000) :
    q∈([313,11113,12073,21193] : List ℕ) := by
  have mem := unrestricted_shortlist h hs four qp q2 sd cut
  simp only [freeCandidates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  all_goals first | decide | skip
  apply (exclude_2539 h hs four _).elim
  exact force_odd_part qp (by norm_num) (by decide) (period_of_factor (by decide)
    (divisor_of_power (fuel:=14) (by decide) (by decide) (by decide +kernel))) four sd
end FourEightSupplier
