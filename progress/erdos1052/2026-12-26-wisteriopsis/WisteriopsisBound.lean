import WisteriopsisTables

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wlw_cover (l : ℕ) (hr : r ∈ [281155584,281156641,504367104,504368161]) :
    ∃ k, k≤61 ∧ (2^61+r)/2^(61-k)%7=2^(l+k)%7 := by
  have cycle : 2^3 ≡ 1 [MOD 7] := by decide
  have hit := cycle.pow (l/3)
  rw [←pow_mul,one_pow] at hit
  have root := hit.mul_right (2^(l%3))
  rw [←pow_add,Nat.div_add_mod,one_mul] at root
  have small : ∃ k, k≤61 ∧ (2^61+r)/2^(61-k)%7=2^(l%3+k)%7 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    have rem : l%3=0 ∨ l%3=1 ∨ l%3=2 := by omega
    rcases rem with hh|hh|hh <;> rw [hh]
    · refine ⟨32,by decide,?_⟩
      rcases hr with rfl|rfl|rfl|rfl <;> decide
    · refine ⟨33,by decide,?_⟩
      rcases hr with rfl|rfl|rfl|rfl <;> decide
    · refine ⟨49,by decide,?_⟩
      rcases hr with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨k,le,eq⟩ := small
  have right := root.symm.mul_right (2^k)
  rw [←pow_add,←pow_add] at right
  exact ⟨k,le,eq.trans right⟩

theorem wlw_ban (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m 62 f x q)
    (top : jsnTop d (bayWidth d) (bayHeight d) 61=2^61+r)
    (hr : r ∈ [281155584,281156641,504367104,504368161]) : False := by
  obtain ⟨k,le,eq⟩ := wlw_cover (bayHeight d%60) hr
  have mt : 62≤m := by have := H.offset;have := H.ou;omega
  have fit := (nym_data bad H).2.1
  have large := H.large
  apply umb_high (p:=7) bad H rfl (show k≤m by omega) (by decide) (by decide)
    (by omega) (by decide)
  rw [←top] at eq
  unfold jsnTop at *
  rw [Nat.div_div_eq_div_mul,←pow_add,
    show bayWidth d-bayHeight d-61+(61-k)=bayWidth d-bayHeight d-k by omega] at eq
  exact eq

theorem wlw_middle (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m 62 f x q)
    (er : e%4=3) :
    jsnTop d (bayWidth d) (bayHeight d) 32≠2^32 := by
  intro head
  obtain ⟨r,top,path⟩ := wlw_start (a:=32) (k:=32) (w:=29) (s:=60) bad H
    (by decide) (by decide) er head head
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases path with path|⟨_,hr⟩
  · exact Bool.noConfusion (path.symm.trans wlw_case)
  exact wlw_ban bad H top hr

theorem wlw_later (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (big : 66≤t) (tr : t%4=2) (er : e%4=3) :
    jsnTop d (bayWidth d) (bayHeight d) (max (t-38) (t/2))≠2^(max (t-38) (t/2)) := by
  intro head
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have fit := (nym_data bad H).2.1
  have low := mlv_cut (i:=t-38) head (by omega) (by omega)
  obtain ⟨_,_,path⟩ := wlw_start (k:=t-38) (w:=37) (s:=62) bad H (by omega) tr er
    head low (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases path with path|⟨eq,_⟩
  · exact Bool.noConfusion (path.symm.trans wlw_full)
  omega

theorem wlw_limit (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3) :
    ∃ a, a≤m ∧ spnRound a=max (t-41) (spnRound (t/2)) ∧
      jsnTop d (bayWidth d) (bayHeight d) a≠2^a ∧ 1≤a := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  by_cases small : t<62
  · obtain ⟨a,dep,eq,miss,pos⟩ := vsc_limit bad H tp tr er
    exact ⟨a,dep,eq.trans (by unfold spnRound;omega),miss,pos⟩
  by_cases mid : t=62
  · subst t
    exact ⟨32,by omega,by decide,wlw_middle bad H er,by decide⟩
  exact ⟨max (t-38) (t/2),by omega,by unfold spnRound;omega,
    wlw_later bad H (by omega) tr er,by omega⟩

def wlwDepth (t e : ℕ) : ℕ :=
  if t%4=2 ∧ e%4=3 then max (t-41) (spnRound (t/2)) else spnDepth t e

theorem wlw_cut (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    (2^wlwDepth t e+1)*2^(bayWidth d-bayHeight d)≤2^wlwDepth t e*(2^bayWidth d-d) := by
  unfold wlwDepth
  split
  next pair =>
    obtain ⟨a,dep,eq,miss,pos⟩ := wlw_limit bad H tp pair.1 pair.2
    rw [←eq]
    exact spn_scale H pos (dep.trans (nym_data bad H).2.1) miss
  exact spn_cut bad H tp

open FiveNoFive FiveSuccessorCatalog

theorem wlw_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := wlwDepth t (padicValNat 2 n)
    let a := t/2
    44≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ t k a
  have old := spn_width D free bad upper
  refine ⟨old.1,?_,old.2.2⟩
  obtain ⟨m,T,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have gap : 44≤δ := old.1
  have eq : t=T := by unfold t δ;omega
  unfold k
  rw [eq]
  exact wlw_cut fail H (by unfold t at eq;omega)

#print axioms wlw_cover
#print axioms wlw_ban
#print axioms wlw_middle
#print axioms wlw_later
#print axioms wlw_limit
#print axioms wlw_cut
#print axioms wlw_width

end FiveSeedForest
