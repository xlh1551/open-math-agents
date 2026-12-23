import NemesiaNode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nem_clear (ok : nemList N=true) : nemClear N=true := by
  simp [nemList] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl
  · exact nem_clear_15376
  · exact nem_clear_30752
  · exact nem_clear_25088
  · exact nem_clear_50176
  exact nem_clear_65041

theorem nem_gap (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 15≤t) : 18≤t := by
  by_contra! small
  have res : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have check : nemAll (e%4) t=true := by
    have ew : e%4=1 ∨ e%4=3 := by omega
    interval_cases t <;> rcases ew with w|w <;> rw [w]
    · exact nem_search_15_1
    · exact nem_search_15_3
    · exact nem_search_16_1
    · exact nem_search_16_3
    · exact nem_search_17_1
    · exact nem_search_17_3
  obtain ⟨i,_,deep,hit⟩ := nem_hit bad H check
  simp only [nemHit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
  rcases hit with ⟨rfl,head⟩|⟨⟨rfl,dv⟩,ok⟩
  · exact mlv_bound bad H tp deep head
  apply nem_no bad H tp deep _ (nem_clear ok)
  change jsnBottom q m (t+10)=2048*(jsnBottom q m (t+10)/2048)
  omega

open FiveNoFive FiveSuccessorCatalog

theorem nem_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    4*bayHeight d+2*bayWidth d+30≤2*padicValNat 2 n := by
  have gap := lav_width D free bad upper
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have nt := nem_gap fail H (by omega)
  omega

#print axioms nem_clear
#print axioms nem_gap
#print axioms nem_width

end FiveSeedForest
