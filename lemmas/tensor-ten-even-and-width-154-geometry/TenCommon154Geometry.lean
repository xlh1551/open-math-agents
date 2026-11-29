import TenCommon154
namespace TenCommon154
open TensorModularMinor TensorSharedBinary Matrix
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
theorem ordinary_entry (i : Fin 1540) (t : Fin 753) :
    packed (m:=1540) (n:=1540) rows i (Fin.castAdd 787 t) =
    binaryDigit (xMask (i.val/154)) t.val * binaryDigit (zMask (i.val%154)) t.val := by
  have h := congrArg (fun w : ℕ => w.testBit t.val) (allBits i)
  change (rows i.val%2^753).testBit t.val=(xMask (i.val/154) &&& zMask (i.val%154)).testBit t.val at h
  simp only [Nat.testBit_mod_two_pow,t.isLt,decide_true,Bool.true_and,Nat.testBit_and] at h
  change binaryDigit (rows i.val) t.val=_
  simp only [binaryDigit,h]
  cases (xMask (i.val/154)).testBit t.val <;> cases (zMask (i.val%154)).testBit t.val <;> simp

theorem ordinary_span {y : Fin 1540→ZMod 2}
    (zero : ∀j : Fin 787,(packed (m:=1540) (n:=1540) inv).mulVec y (Fin.natAdd 753 j)=0) :
    ∃x : Fin 753→ZMod 2, ∀i : Fin 1540,
      ∑t : Fin 753,(binaryDigit (xMask (i.val/154)) t.val * binaryDigit (zMask (i.val%154)) t.val)*x t=y i := by
  obtain ⟨x,h⟩ := private_span zero
  refine ⟨x,fun i => ?_⟩
  have row := congrFun h i
  change (∑t : Fin 753,packed (m:=1540) (n:=1540) rows i (Fin.castAdd 787 t)*x t)=y i at row
  simpa only [ordinary_entry] using row
end TenCommon154
#print axioms TenCommon154.ordinary_span
