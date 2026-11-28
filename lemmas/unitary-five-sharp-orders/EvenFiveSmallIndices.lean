import EvenFiveFullOrders
namespace EvenFiveOrders

private theorem ord30 {p : ℕ} (last : (4:ZMod p)^30=1)
    (early : ∀ k : Fin 30, k.val≠0 → (4:ZMod p)^k.val≠1) :
    orderOf (4:ZMod p)=30 := by
  apply (orderOf_eq_iff (by decide : 0<30)).mpr
  refine ⟨last,?_⟩
  intro k lt pos
  exact early ⟨k,lt⟩ pos.ne'

theorem index_fifteen {t : ℕ} (ht : Odd t) (hd : 15∣t) :
    61∣4^t+1 ∧ 1321∣4^t+1 ∧ orderOf (4:ZMod 61)=30 ∧ orderOf (4:ZMod 1321)=30 := by
  have dv := OddFiveSeeds.odd_divisor_seed (b:=4) ht hd
  exact ⟨(show 61∣4^15+1 by decide).trans dv,(show 1321∣4^15+1 by decide).trans dv,
    ord30 (by decide) (by decide +kernel),ord30 (by decide) (by decide +kernel)⟩

#print axioms index_fifteen
end EvenFiveOrders
