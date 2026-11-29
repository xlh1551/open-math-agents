import Ternary764Order
namespace Ternary764
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem composite : ¬cofactor.Prime := by
  intro pp
  have cop : Nat.Coprime 2 cofactor := by decide +kernel
  have fermat := Nat.ModEq.pow_card_sub_one_eq_one pp cop
  have actual : FermatIndexClosure.power 2 1205 (cofactor-1) cofactor≠1 := by decide +kernel
  rw [FermatIndexClosure.power_eq (by decide +kernel : cofactor-1<2^1205)] at actual
  exact actual (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt big] using fermat)
end Ternary764
