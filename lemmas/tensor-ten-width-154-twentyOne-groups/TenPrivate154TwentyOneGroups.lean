import TenPrivate154PartialSum
import TenPrivate154FirstComplete
import TenGrouped154B0Complete
import TenGrouped154B2Complete
import TenGrouped154B3Complete
import TenGrouped154B4Complete
import TenGrouped154B5Complete
import TenGrouped154B6Complete
import TenGrouped154B7Complete
import TenGrouped154B8Complete
import TenGrouped154B9Complete
import TenGrouped154B10Complete
import TenGrouped154B11Complete
import TenGrouped154B12Complete
import TenGrouped154B13Complete
import TenGrouped154B14Complete
import TenGrouped154B15Complete
import TenGrouped154B16Complete
import TenGrouped154B17Complete
import TenGrouped154B18Complete
import TenGrouped154B19Complete
import TenGrouped154B20Complete
namespace TenDual154
open Finset Module LinearMap
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
private def groups : Finset (Fin 22) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20}
set_option backward.isDefEq.respectTransparency true
private theorem pack (g : Fin 22) (d : BlockP g→X×Z)
    (h : Function.Injective ((blockRestriction g).comp (projectedParameters g d))) :
    ∃e : BlockP g→X×Z, Function.Injective ((blockRestriction g).comp (projectedParameters g e)) := ⟨d,h⟩
private theorem w0 : ∃d : BlockP (0 : Fin 22)→X×Z, Function.Injective ((blockRestriction 0).comp (projectedParameters 0 d)) :=
  @pack 0 TenGrouped154B0.directions TenGrouped154B0.certified
private theorem w1 : ∃d : BlockP (1 : Fin 22)→X×Z, Function.Injective ((blockRestriction 1).comp (projectedParameters 1 d)) :=
  @pack 1 TenPrivate154B1.directions TenPrivate154B1.first_certified
private theorem w2 : ∃d : BlockP (2 : Fin 22)→X×Z, Function.Injective ((blockRestriction 2).comp (projectedParameters 2 d)) :=
  @pack 2 TenGrouped154B2.directions TenGrouped154B2.certified
private theorem w3 : ∃d : BlockP (3 : Fin 22)→X×Z, Function.Injective ((blockRestriction 3).comp (projectedParameters 3 d)) :=
  @pack 3 TenGrouped154B3.directions TenGrouped154B3.certified
private theorem w4 : ∃d : BlockP (4 : Fin 22)→X×Z, Function.Injective ((blockRestriction 4).comp (projectedParameters 4 d)) :=
  @pack 4 TenGrouped154B4.directions TenGrouped154B4.certified
private theorem w5 : ∃d : BlockP (5 : Fin 22)→X×Z, Function.Injective ((blockRestriction 5).comp (projectedParameters 5 d)) :=
  @pack 5 TenGrouped154B5.directions TenGrouped154B5.certified
private theorem w6 : ∃d : BlockP (6 : Fin 22)→X×Z, Function.Injective ((blockRestriction 6).comp (projectedParameters 6 d)) :=
  @pack 6 TenGrouped154B6.directions TenGrouped154B6.certified
private theorem w7 : ∃d : BlockP (7 : Fin 22)→X×Z, Function.Injective ((blockRestriction 7).comp (projectedParameters 7 d)) :=
  @pack 7 TenGrouped154B7.directions TenGrouped154B7.certified
private theorem w8 : ∃d : BlockP (8 : Fin 22)→X×Z, Function.Injective ((blockRestriction 8).comp (projectedParameters 8 d)) :=
  @pack 8 TenGrouped154B8.directions TenGrouped154B8.certified
private theorem w9 : ∃d : BlockP (9 : Fin 22)→X×Z, Function.Injective ((blockRestriction 9).comp (projectedParameters 9 d)) :=
  @pack 9 TenGrouped154B9.directions TenGrouped154B9.certified
private theorem w10 : ∃d : BlockP (10 : Fin 22)→X×Z, Function.Injective ((blockRestriction 10).comp (projectedParameters 10 d)) :=
  @pack 10 TenGrouped154B10.directions TenGrouped154B10.certified
private theorem w11 : ∃d : BlockP (11 : Fin 22)→X×Z, Function.Injective ((blockRestriction 11).comp (projectedParameters 11 d)) :=
  @pack 11 TenGrouped154B11.directions TenGrouped154B11.certified
private theorem w12 : ∃d : BlockP (12 : Fin 22)→X×Z, Function.Injective ((blockRestriction 12).comp (projectedParameters 12 d)) :=
  @pack 12 TenGrouped154B12.directions TenGrouped154B12.certified
private theorem w13 : ∃d : BlockP (13 : Fin 22)→X×Z, Function.Injective ((blockRestriction 13).comp (projectedParameters 13 d)) :=
  @pack 13 TenGrouped154B13.directions TenGrouped154B13.certified
private theorem w14 : ∃d : BlockP (14 : Fin 22)→X×Z, Function.Injective ((blockRestriction 14).comp (projectedParameters 14 d)) :=
  @pack 14 TenGrouped154B14.directions TenGrouped154B14.certified
private theorem w15 : ∃d : BlockP (15 : Fin 22)→X×Z, Function.Injective ((blockRestriction 15).comp (projectedParameters 15 d)) :=
  @pack 15 TenGrouped154B15.directions TenGrouped154B15.certified
private theorem w16 : ∃d : BlockP (16 : Fin 22)→X×Z, Function.Injective ((blockRestriction 16).comp (projectedParameters 16 d)) :=
  @pack 16 TenGrouped154B16.directions TenGrouped154B16.certified
private theorem w17 : ∃d : BlockP (17 : Fin 22)→X×Z, Function.Injective ((blockRestriction 17).comp (projectedParameters 17 d)) :=
  @pack 17 TenGrouped154B17.directions TenGrouped154B17.certified
private theorem w18 : ∃d : BlockP (18 : Fin 22)→X×Z, Function.Injective ((blockRestriction 18).comp (projectedParameters 18 d)) :=
  @pack 18 TenGrouped154B18.directions TenGrouped154B18.certified
private theorem w19 : ∃d : BlockP (19 : Fin 22)→X×Z, Function.Injective ((blockRestriction 19).comp (projectedParameters 19 d)) :=
  @pack 19 TenGrouped154B19.directions TenGrouped154B19.certified
private theorem w20 : ∃d : BlockP (20 : Fin 22)→X×Z, Function.Injective ((blockRestriction 20).comp (projectedParameters 20 d)) :=
  @pack 20 TenGrouped154B20.directions TenGrouped154B20.certified
private theorem on_twentyOne (P : Fin 22→Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20)
    (g : Fin 22) (hm : g∈groups) : P g := by
  simp only [groups,mem_insert,mem_singleton] at hm
  rcases hm with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · exact e.symm ▸ h0
  · exact e.symm ▸ h1
  · exact e.symm ▸ h2
  · exact e.symm ▸ h3
  · exact e.symm ▸ h4
  · exact e.symm ▸ h5
  · exact e.symm ▸ h6
  · exact e.symm ▸ h7
  · exact e.symm ▸ h8
  · exact e.symm ▸ h9
  · exact e.symm ▸ h10
  · exact e.symm ▸ h11
  · exact e.symm ▸ h12
  · exact e.symm ▸ h13
  · exact e.symm ▸ h14
  · exact e.symm ▸ h15
  · exact e.symm ▸ h16
  · exact e.symm ▸ h17
  · exact e.symm ▸ h18
  · exact e.symm ▸ h19
  · exact e.symm ▸ h20
private def admitted (g : Fin 22) : Prop :=
  ∃d : BlockP g→X×Z, Function.Injective ((blockRestriction g).comp (projectedParameters g d))
private theorem has_directions (g : Fin 22) (hm : g∈groups) : admitted g :=
  on_twentyOne admitted w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 g hm

theorem twentyOne_group_lower : 233192 ≤ finrank F ↥(oldSpace ⊔ range shared : Submodule F Ambient) := by
  classical
  let d (g : groups) := (has_directions g.val g.property).choose
  have h:=partial_chart_rank groups d (fun g => (has_directions g.val g.property).choose_spec)
  have count : (∑g : groups,Fintype.card (BlockP g.val))=116316 := by
    simp only [BlockP,Fintype.card_prod,Fintype.card_fin]
    decide +kernel
  rw [count] at h
  exact h
end TenDual154
#print axioms TenDual154.twentyOne_group_lower
