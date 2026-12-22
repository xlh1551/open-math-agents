import FennelRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fennel_data (H : EndiveRecord e d j h u g m t f x q)
    (gs : g=49 ∨ g=57) (lo : 27≤u) (pref : n=(q-1)/2^(m-16)) :
    n∈fennelAllowed t ∧ (d-1)/2^u+f=2^(x+1)+n/2^(17-t) ∧
    (d-1)/2^u%15=fennelY t n 0 := by
  have lg := H.large
  have ux := H.ux
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  have sp := H.main.split
  have lt := H.main.lt
  have step := endive_gap H
  have oh := H.odd
  have em : 1=e%4 := by omega
  have first : 8≤t := by omega
  have last : t≤16 := by omega
  have xm : (x+1)%4=t%4 := by omega
  have deep : 16≤m := by omega
  have room : 16≤j-h := by omega
  let p := (2^j-d)/2^(j-h-16)
  have top : endiveHigh (p/256)=true := by
    have eq : p/256=(2^j-d)/2^(j-h-8) := by
      unfold p
      rw [show (256:ℕ)=2^8 by decide,Nat.div_div_eq_div_mul,←pow_add,
        show j-h-16+8=j-h-8 by omega]
    exact (endive_high H.band (by omega : j=j-h+h) oh (by omega) eq).2.2
  obtain ⟨low,high,hi⟩ := fennel_high H.band (by omega : j=j-h+h) oh room rfl
  obtain ⟨a,b⟩ := fennel_band H.band room deep (by omega) rfl pref
  obtain ⟨lowtest,rest⟩ := fennel_low H.main H.band.legal H.eight (by omega) H.room
    ux em xm (by omega) off deep pref
  exact ⟨fennel_table hi top lowtest low high a b first last,rest⟩

theorem fennel_block (gs : g=49 ∨ g=57) (first : 8≤t)
    (last : 2*t+25≤g) (allowed : n∈fennelAllowed t) : fennelRow g t n=true := by
  have check : fennelBlock g=true := gs.elim
    (by rintro rfl;exact fennel_small) (by rintro rfl;exact fennel_large)
  rw [fennelBlock,List.all_eq_true] at check
  have row := check (t-8) (List.mem_range.mpr (by omega))
  rw [show 8+(t-8)=t by omega,List.all_eq_true] at row
  exact row n allowed

#print axioms fennel_data
#print axioms fennel_block

end FiveSeedForest
