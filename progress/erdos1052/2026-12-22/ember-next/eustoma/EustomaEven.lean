import EustomaCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem eust_high (H : EustData e d f x j h u t (2*k) q)
    (sq : q=2^u+T^2) (high : u<k) (tr : T%3=0) : False := by
  have eq := eust_prefix H sq high
  have sc := H.scale
  have time := H.time
  have oh := H.oh
  have hh := H.high.high
  have ev : (j-(h-2+u))%2=0 := by omega
  have pos : 1≤j-(h-2+u) := by omega
  have eu : 2∣2^(j-(h-2+u)) := pow_dvd_pow 2 pos
  have ep : 2∣2^(k+1-u)*T :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 1≤k+1-u by omega)) _
  have et : 3∣2^(k+1-u)*T := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero tr) _
  have pm := nerine_fifteen (ixora_zero H.legal (i:=h-2+u) (by omega))
  have md := bell_even ev
  omega

theorem eust_even {R : ℤ} (H : EustData e d f x j h u t m q)
    (ev : j%2=0) (eq : (q:ℤ)=2^u+(1-2^t*R)^2) : False := by
  have sc := H.scale
  obtain ⟨k,hk⟩ : ∃ k, m=2*k := ⟨m/2,by omega⟩
  subst m
  obtain ⟨T,sq,adj⟩ := eust_square eq
  have tr := eust_mod H ev sq
  rcases le_or_gt k u with low|high
  · exact eust_low H sq low tr adj
  exact eust_high H sq high tr

theorem eust_upper {R : ℤ} (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (ev : bayWidth d%2=0) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    let u := 2*bayWidth d-e
    let t := (u+1)/2
    (e:ℤ)≤2^u+(1-2^t*R)^2 := by
  intro u t
  obtain ⟨f,x,m,q,H,side⟩ := eust_data bad upper res
  exact side.resolve_right (eust_even H ev)

open FiveNoFive FiveSuccessorCatalog

theorem eust_height {S : Finset ℕ} {R : ℤ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (ev : bayWidth d%2=0)
    (res : (2:ℤ)^(padicValNat 2 n/2) ≡ R [ZMOD padicValNat 2 n])
    (small : let u := 2*bayWidth d-padicValNat 2 n
             (2:ℤ)^u+(1-2^((u+1)/2)*R)^2<padicValNat 2 n) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact small.not_ge (eust_upper ⟨n,S,D,free,rfl,fail⟩ upper ev res)

#print axioms eust_high
#print axioms eust_even
#print axioms eust_upper
#print axioms eust_height

end FiveSeedForest
