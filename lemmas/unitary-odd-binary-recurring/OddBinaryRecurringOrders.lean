import OddBinaryLayerTable0
import OddBinaryLayerTable20
import OddBinaryLayerTable40
import OddBinaryLayerTable60
import OddBinaryLayerTable80
import OddBinaryLayerTable100
import OddBinaryLayerTable120
import OddBinaryLayerTable140
import OddBinaryLayerTable160
import OddBinaryLayerTable180
import OddBinaryLayerTable200
import OddBinaryLayerTable220
namespace OddBinaryIndices
def layerRows : List LayerRow := layerRows0++layerRows20++layerRows40++layerRows60++layerRows80++layerRows100++layerRows120++layerRows140++layerRows160++layerRows180++layerRows200++layerRows220
theorem rows_checked : layerRows.all checkedRow=true := by
  simp only [layerRows,List.all_append,rowsChecked0,rowsChecked20,rowsChecked40,rowsChecked60,rowsChecked80,rowsChecked100,rowsChecked120,rowsChecked140,rowsChecked160,rowsChecked180,rowsChecked200,rowsChecked220,Bool.and_self]

def repeatedIndex (d : ℕ) : Prop := ∃ r k : ℕ, ∃ u∈layerRows, r.Prime ∧ 0<k ∧
  d=r^(k+1) ∧ r%u.t=u.c ∧ k%u.period=u.offset

theorem repeated_pair {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (dv : d∣padicValNat 2 n) (hit : repeatedIndex d) :
    ∃ p q : ℕ, p≠q ∧ p∈largeBinary n ∧ q∈largeBinary n ∧
      orderOf (2:ZMod p)=2*d ∧ orderOf (2:ZMod q)=2*d := by
  obtain ⟨r,k,u,mem,rp,kp,rfl,rc,kc⟩ := hit
  exact pair_of_row h hs mo rp dv kp (List.all_eq_true.mp rows_checked u mem) rc kc

theorem recurring_mod_nine {n r k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (rp : r.Prime) (dv : r^(k+1)∣padicValNat 2 n) (different : r%9≠1) (phase : k%3=1) :
    ∃ p q : ℕ, p≠q ∧ p∈largeBinary n ∧ q∈largeBinary n ∧
      orderOf (2:ZMod p)=2*r^(k+1) ∧ orderOf (2:ZMod q)=2*r^(k+1) := by
  have rt := (dvd_pow_self r (Nat.succ_ne_zero k)).trans dv
  have six := all_one_mod_six h hs mo rt
  rcases (show r%18=7 ∨ r%18=13 by omega) with seven|thirteen
  · exact pair_of_row h hs mo rp dv (by omega) (u:=⟨19,18,7,3,1⟩) (by decide +kernel) seven phase
  · exact pair_of_row h hs mo rp dv (by omega) (u:=⟨19,18,13,3,1⟩) (by decide +kernel) thirteen phase
end OddBinaryIndices
