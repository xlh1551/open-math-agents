import TenPrivate154Assemble
namespace TenDual154
open TensorModularMinor Finset LinearMap Module
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev LocalMiddle (g : Fin 22) := Fin (if g.val=0 then 8 else 7)
def pointStart (g : Fin 22) := if g.val=0 then 0 else 4+34*g.val
def middleStart (g : Fin 22) := if g.val=0 then 0 else 1+7*g.val
def blockPoint (g : Fin 22) (t : BlockP g) : Fin 752 := ⟨pointStart g + t.1.val,by
  have lt:=t.1.isLt; unfold pointStart; split <;> rename_i h <;> simp only [h,if_true,if_false] at lt <;> omega⟩
def blockCoord (g : Fin 22) (j : LocalMiddle g) : Fin 155 := ⟨middleStart g+j.val,by
  have lt:=j.isLt; unfold middleStart; split <;> rename_i h <;> simp only [h,if_true,if_false] at lt <;> omega⟩

private theorem zero_window : ∀g h : Fin 22,g≠h → ∀j : LocalMiddle g,
  ((pointY (8*groupAt (blockCoord g j).val+localAt (blockCoord g j).val)) >>> pointStart h)%
      2^(if h.val=0 then 38 else 34)=0 := by decide +kernel

theorem different_middle_zero (g h : Fin 22) (ne : g≠h) (j : LocalMiddle g) (t : BlockP h) :
    middlePoint (blockPoint h t).val (blockCoord g j)=0 := by
  have b:=congrArg (fun z : ℕ => z.testBit t.1.val) (zero_window g h ne j)
  simp only [Nat.testBit_mod_two_pow,t.1.isLt,decide_true,Bool.true_and,Nat.testBit_shiftRight,Nat.zero_testBit] at b
  change binaryDigit _ (pointStart h+t.1.val)=0
  simp only [binaryDigit,b,Bool.false_eq_true,if_false]

noncomputable def blockRestriction (g : Fin 22) : Residual →ₗ[F] BlockC g where
  toFun y r := y (blockCoord g r.1) r.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def localColumn (g : Fin 22) (t : BlockP g) (dir : X×Z) : Ambient :=
  let p := blockPoint g t
  tensor dir.1 (middlePoint p.val) (pz p.val) + tensor (px p.val) (middlePoint p.val) dir.2
theorem localColumn_mem (g : Fin 22) (t : BlockP g) (dir : X×Z) : localColumn g t dir∈oldSpace :=
  oldSpace.add_mem (Submodule.subset_span (OldColumn.first (blockPoint g t) _))
    (Submodule.subset_span (OldColumn.last (blockPoint g t) _))
theorem off_column (g h : Fin 22) (ne : g≠h) (t : BlockP h) (dir : X×Z) :
    blockRestriction g (projection (localColumn h t dir))=0 := by
  funext r
  change (∑i : Fin 1540, binaryDigit (TenCommon154.inv (753+r.2.val)) i.val *
    localColumn h t dir ⟨i.val/154,by omega⟩ (blockCoord g r.1) ⟨i.val%154,Nat.mod_lt _ (by decide)⟩)=0
  simp only [localColumn,Pi.add_apply,tensor,different_middle_zero g h ne,mul_zero,zero_mul,add_zero,sum_const_zero]

noncomputable def projectedParameters (g : Fin 22) (dir : BlockP g → X×Z) :
    (BlockP g → F) →ₗ[F] Residual :=
  ∑t : BlockP g,(LinearMap.proj t).smulRight (projection (localColumn g t (dir t)))

theorem full_from_diagonal (dir : ∀g,BlockP g→X×Z)
    (checked : ∀g,Function.Injective ((blockRestriction g).comp (projectedParameters g (dir g)))) :
    oldSpace⊔range shared=⊤ := by
  refine full_from_blocks (fun g => projectedParameters g (dir g)) blockRestriction ?_ checked ?_
  · intro g
    rintro _ ⟨x,rfl⟩
    simp only [projectedParameters,LinearMap.sum_apply,smulRight_apply,proj_apply]
    apply Submodule.sum_mem
    intro t _
    exact Submodule.smul_mem _ _ ⟨_,localColumn_mem g t (dir g t),rfl⟩
  · intro i j ne
    apply LinearMap.ext
    intro x
    simp only [comp_apply,projectedParameters,LinearMap.sum_apply,smulRight_apply,proj_apply,map_sum,map_smul,
      off_column i j ne,smul_zero,sum_const_zero,LinearMap.zero_apply]
end TenDual154
#print axioms TenDual154.different_middle_zero
#print axioms TenDual154.full_from_diagonal
