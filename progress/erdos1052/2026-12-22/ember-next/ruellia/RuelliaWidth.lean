import RuelliaLength

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_nz (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (deep : k≤m)
    (cut : 2^k*(2^bayWidth d-d)<(2^(k+1)-1)*2^(bayWidth d-bayHeight d)) :
    pavC d k≠0 := by
  intro z
  have eq := pav_sum bad H deep
  have fit := deep.trans (nym_data bad H).2.1
  have id : 2^(k+1)-1=jsnTop d (bayWidth d) (bayHeight d) k := by omega
  have lo := Nat.mul_le_mul_left (2^k) (Nat.div_mul_le_self (2^bayWidth d-d)
    (2^(bayWidth d-bayHeight d-k)))
  rw [mul_left_comm (2^k),←pow_add,Nat.add_sub_of_le fit] at lo
  rw [id,jsnTop] at cut
  exact cut.not_ge lo

theorem rll_limit (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) (zero : pavC d (t/2)=0) :
    5≤u ∧ u≤qisDepth t+1 := by
  obtain ⟨a,l,floor,cap,z,nz,len,lp,_⟩ := rll_last bad H tp zero
  have short := rll_length bad H tp floor (by omega) z nz len
  have md := (rll_phase bad H tp zero).2.1
  have off := H.offset
  have less : a<qisDepth t := by
    by_contra! small
    exact rll_nz bad H (by omega : qisDepth t≤m) (qis_bound bad H tp)
      (pav_below bad H (by omega) z small)
  omega

open FiveNoFive FiveSuccessorCatalog

theorem rll_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let e := padicValNat 2 n
    let u := 2*bayWidth d-e
    let t := (2*e-(4*bayHeight d+2*bayWidth d))/2+3
    let a := t/2
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) ∨
      (bayHeight d%60=1 ∧ u%4=1 ∧ t%4=1 ∧ e%4=1 ∧ 5≤u ∧ u≤qisDepth t+1) := by
  intro e u t a
  have gap := ole_width D free bad upper
  obtain ⟨m,b,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have tp : 25≤b := by omega
  have eq : t=b := by unfold t e;omega
  have id : u=elmDistance (padicValNat 2 n) (2*bayWidth d) := by
    unfold u e elmDistance;omega
  unfold a
  rw [eq,id]
  by_cases zero : pavC d (b/2)=0
  · obtain ⟨ph,up,bp,ep⟩ := rll_phase fail H tp zero
    exact Or.inr ⟨ph,up,bp,ep,rll_limit fail H tp zero⟩
  exact Or.inl (pav_upper fail H (by omega) zero)

#print axioms rll_nz
#print axioms rll_limit
#print axioms rll_width

end FiveSeedForest
