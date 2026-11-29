import FivefoldDoubleCount
import FivefoldScanAll
import FivefoldOrderInjective
import FiveSuccessorDivisorFinal
namespace FivefoldPool
open FiveNoFive FiveSuccessorPool FermatSquarefree Finset
set_option autoImplicit false

theorem doubled_successor_family {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n)
    (high : 32≤p) (pr : (block p).Prime) :
    2*((((p-2)/5).divisors).erase 1).card+1≤(orderFamily n S p).card := by
  obtain ⟨om,_,res,five,hit⟩ := prime_shift_profile D pp pa pr
  apply both_orders_from D big h13 pp pa high pr
  · intro d du one seven
    exact all_divisor_orders D big h13 om res five hit du one seven
  · exact FivefoldPool.passpoolTree
  · exact FivefoldOrders.exact_injective

theorem at_least_three {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n)
    (high : 32≤p) (pr : (block p).Prime) : 3≤(orderFamily n S p).card := by
  have count := doubled_successor_family D big h13 pp pa high pr
  let u := (p-2)/5
  have pos : 1<u := by dsimp [u];omega
  have mem : u∈u.divisors.erase 1 := mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩⟩
  have one := card_pos.mpr (show (u.divisors.erase 1).Nonempty from ⟨u,mem⟩)
  change 2*(u.divisors.erase 1).card+1≤_ at count
  omega
end FivefoldPool
#print axioms FivefoldPool.doubled_successor_family
#print axioms FivefoldPool.at_least_three
