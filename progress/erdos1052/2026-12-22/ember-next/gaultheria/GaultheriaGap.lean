import FothergillaReach

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gau_cut (H : FotRun e d u g m f x q b) (deep : b+k≤m) (le : i≤k) :
    fotX d b k/2^(k-i)=fotX d b i := by
  have start := H.start
  have sz := (nym_data H.bad H.main).2.1
  have p : 0<2^(k-i) := by positivity
  have top : jsnTop d (bayWidth d) (bayHeight d) (b+k)/2^(k-i)=
      jsnTop d (bayWidth d) (bayHeight d) (b+i) := by
    unfold jsnTop
    rw [Nat.div_div_eq_div_mul,←pow_add,
      show bayWidth d-bayHeight d-(b+k)+(k-i)=bayWidth d-bayHeight d-(b+i) by omega]
  have pow : 31*2^(b+k-4)=2^(k-i)*(31*2^(b+i-4)) := by
    rw [mul_left_comm _ 31,←pow_add,show k-i+(b+i-4)=b+k-4 by omega]
  rw [(fot_top H deep).1,(fot_top H (by omega : b+i≤m)).1,
    pow,add_comm _ (fotX d b k),Nat.add_mul_div_left _ _ p] at top
  omega

theorem gau_ones (H : FotRun e d u g m f x q b) (deep : b+k≤m)
    (hit : fotX d b k=2^k-1) (le : i≤k) : fotX d b i=2^i-1 := by
  rw [←gau_cut H deep le,hit]
  have eq : 2^i*2^(k-i)=2^k := by rw [←pow_add,Nat.add_sub_of_le le]
  have pos : 0<2^(k-i) := by positivity
  have pp : 0<2^i := by positivity
  apply le_antisymm
  swap
  · apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.sub_mul,one_mul,eq]
    omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel pp,eq]
  have : 0<2^k := by positivity
  omega

def gauTest (p l r : ℕ) (I : List ℕ) : Bool :=
  I.all fun i => !((31*2^(r+i)+(2^i-1))%p == 2^(l+(4+r+i))%p)

def gauIndices : List ℕ := [70,90,214,168,260,144,297,166,222,81,25,55,167]

theorem gau_test {I : List ℕ} (H : FotRun e d u g m f x q b) (deep : b+k≤m)
    (hit : fotX d b k=2^k-1) (range : ∀ i∈I, i≤k)
    (pp : p.Prime) (oddp : p≠2) (sp : p≤349) (cycle : 2^N ≡ 1 [MOD p])
    (lh : l=bayHeight d%N) (rb : r=(b-4)%N) : gauTest p l r I=true := by
  have lg := H.main.large
  have start := H.start
  have sz := (nym_data H.bad H.main).2.1
  have small := ulmus_small H.bad (by omega : 8*p≤e)
  rw [gauTest,List.all_eq_true]
  intro i hi
  have le := range i hi
  have top := (fot_top H (by omega : b+i≤m)).1
  rw [gau_ones H deep hit le] at top
  have eq := H.main.band.sum
  generalize hx : 2^bayWidth d-d=D at eq
  rw [show bayWidth d=bayHeight d+(b+i)+(bayWidth d-bayHeight d-(b+i)) by omega,
    pow_add] at eq
  have fl := endive_floor H.main.band.pos eq (by positivity)
  unfold jsnTop at top
  rw [hx] at top
  rw [top] at fl
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
  intro bad
  have md := (wei_reduce cycle rb).mul_right (2^i)
  rw [←pow_add,←pow_add,show b-4+i=b+i-4 by omega] at md
  have right := (wei_reduce cycle rb).mul_right (2^(4+i))
  rw [←pow_add,←pow_add,show b-4+(4+i)=b+i by omega,show r+(4+i)=4+r+i by omega] at right
  have rt := (wei_reduce cycle lh).mul right
  rw [←pow_add,←pow_add] at rt
  have aux := (((md.mul_left 31).add_right (2^i-1)).trans
    (show 31*2^(r+i)+(2^i-1) ≡ 2^(l+(4+r+i)) [MOD p] from bad)).trans rt.symm
  have fl' : (d-1)/2^(bayWidth d-bayHeight d-(b+i))+1+(31*2^(b+i-4)+(2^i-1))=
      2^(bayHeight d+(b+i)) := by omega
  rw [←fl'] at aux
  exact saffron_avoid H.bad pp oddp small _ (Nat.add_modEq_right_iff.mp aux.symm)

set_option maxHeartbeats 24000000

theorem gau_table : ∀ x y : Fin 7, gauTest 29 (4*x.val+1) (4*y.val) (List.range 28)=true →
    x.val=0 ∧ y.val=0 := by decide +kernel

theorem gau_large : ∀ x y : Fin 29, gauTest 59 (12*x.val+1) (12*y.val) (List.range 58)=true →
    gauTest 349 (12*x.val+1) (12*y.val) gauIndices=true →
    x.val=0 ∧ y.val=0 := by decide +kernel

theorem gau_cycle : ∀ a : Fin 59, a.val=0 ∨ ∃ i : Fin 58, (a.val+2^i.val)%59=0 := by
  decide +kernel

theorem gau_index : ∀ i : Fin 58, (2^i.val+1)%59=0 → i.val=29 := by decide +kernel

theorem gau_phase (H : FotRun e d u g m f x q b) :
    bayHeight d%60=1 ∧ (b-4)%60=0 ∧ 424≤b := by
  obtain ⟨deep,ph,x52⟩ := fot_first H
  have start := H.start
  have room : b+49≤m := by omega
  have hit : fotX d b 49=2^49-1 := (gau_cut H deep (by decide : 49≤52)).symm.trans x52
  have ok : bayHeight d%60=1 ∧ (b-4)%60=0 := by
    rcases ph with h|⟨hl,rb⟩
    · exact h
    have wrong := gau_test (I:=[2]) H room hit (by simp) (by decide) (by decide) (by decide)
      (by decide : 2^60 ≡ 1 [MOD 61]) hl.symm rb.symm
    exact ((by decide : gauTest 61 13 24 [2]≠true) wrong).elim
  let U : Fin 7 := ⟨bayHeight d%28/4,by omega⟩
  let V : Fin 7 := ⟨(b-4)%28/4,by omega⟩
  have table := gau_table U V (gau_test H room hit
    (by intro i hi;rw [List.mem_range] at hi;omega)
    (by decide) (by decide) (by decide) (by decide : 2^28 ≡ 1 [MOD 29])
    (by dsimp [U];omega) (by dsimp [V];omega))
  dsimp only [U,V] at table
  have dv : 420∣b-4 := (show Nat.lcm 60 28=420 by decide) ▸
    Nat.lcm_dvd (by omega : 60∣b-4) (by omega : 28∣b-4)
  exact ⟨ok.1,ok.2,by omega⟩

theorem gau_height (H : FotRun e d u g m f x q b) : bayHeight d%348=1 := by
  obtain ⟨hl,rb,start⟩ := gau_phase H
  obtain ⟨deep,x298⟩ := fot_second H hl rb (by omega)
  have room : b+297≤m := by omega
  have hit : fotX d b 297=2^297-1 := (gau_cut H deep (by decide : 297≤298)).symm.trans x298
  let U : Fin 29 := ⟨bayHeight d%348/12,by omega⟩
  let V : Fin 29 := ⟨(b-4)%348/12,by omega⟩
  have h : 12*U.val+1=bayHeight d%348 := by dsimp [U];omega
  have v : 12*V.val=(b-4)%348 := by dsimp [V];omega
  have table := gau_large U V
    (gau_test H room hit (by intro i hi;rw [List.mem_range] at hi;omega)
      (by decide) (by decide) (by decide) (by decide : 2^348 ≡ 1 [MOD 59]) h v)
    (gau_test H room hit (by intro i hi;simp [gauIndices] at hi;omega)
      (by decide) (by decide) (by decide) (by decide : 2^348 ≡ 1 [MOD 349]) h v)
  omega

theorem gau_no (H : FotRun e d u g m f x q b) : False := by
  have start := (gau_phase H).2.2
  have lg := H.main.large
  have gap : 2^57∣fotBase d u b :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 57≤b-10)) _
  have dv : 59∣fotBase d u b := ursinia_gap H.bad (by decide) (by decide) (by omega)
    gau_cycle (fot_base H) gap
  have low : 59∣(d-1)/2^u := ((show Nat.Coprime 59 2 by decide).pow_right (b-10)).dvd_of_dvd_mul_left dv
  have height := gau_height H
  have shift := cms_shift H.main
  rw [H.low] at shift
  have ux := H.main.ux
  have off := H.main.offset
  have sc := H.main.scale
  have grade := H.main.grade
  have sp := H.main.main.split
  have lt := H.main.main.lt
  have cycle : 2^58 ≡ 1 [MOD 59] := by decide
  have phase := wei_reduce cycle (show 11=(x+1)%58 by omega)
  unfold Nat.ModEq at phase
  have div : 59∣f := by omega
  have prod : 59∣2^e+1 := by
    rw [←H.main.main.df]
    exact dvd_mul_of_dvd_right div _
  have test := (wei_reduce cycle (rfl : e%58=_)).add_right 1
  unfold Nat.ModEq at test
  have res : e%58=29 := gau_index ⟨e%58,by omega⟩ (test.symm.trans (Nat.mod_eq_zero_of_dvd prod))
  have index : 29∣e := by omega
  obtain ⟨n,S,D,_,rfl,_⟩ := H.bad
  exact cassia_index_residue D index (by decide)

open FiveNoFive FiveSuccessorCatalog

theorem gau_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let e := padicValNat 2 n
    let r := 4*bayHeight d+2*bayWidth d
    (r+16=2*e → bayHeight d%1260=1 ∧ 2^2542≤e) ∧
    (2*e<r+24 → bayHeight d%1260=1 ∧ 2^2534≤e) := by
  intro e r
  have bh := bor_width D free bad upper
  have dh := dor_width D free bad upper
  dsimp only at bh dh
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad e d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have odd : e%6=1 := D.residue
  have gap : r+16=2*e → bayHeight d%1260=1 ∧ 2^2542≤e := by
    intro eq
    have ht : t=11 := by omega
    have w : e%4=3 := by omega
    subst t
    rcases dor_limit fail H (Or.inl ⟨rfl,w⟩) with res|⟨_,start,top,low⟩
    · exact res
    obtain ⟨b,run⟩ := fot_run fail H w start top low
    exact (gau_no run).elim
  refine ⟨gap,?_⟩
  intro sm
  by_cases w : e%4=1
  · exact dh.2 w sm
  by_cases hi : r+16=2*e
  · exact ⟨(gap hi).1,(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by decide : 2534≤2542)).trans (gap hi).2⟩
  exact bh.2.2 (by omega)

#print axioms gau_cut
#print axioms gau_ones
#print axioms gau_test
#print axioms gau_table
#print axioms gau_large
#print axioms gau_cycle
#print axioms gau_index
#print axioms gau_phase
#print axioms gau_height
#print axioms gau_no
#print axioms gau_width

end FiveSeedForest
