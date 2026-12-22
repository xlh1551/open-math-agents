import IndigoferaPositive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jsn_band (band : LantanaBand d j a D l q)
    (start : 2≤k) (size : k≤a) (deep : k≤m) (scale : l+2=m)
    (pref : p=D/2^(a-k)) (quot : n=(q-1)/2^(m-k)) :
    p^2<2^(k+2)*(n+1) ∧ 2^(k+2)*n<(p+1)^2 := by
  let B := 2^(a-k)
  let Z := 2^(m-k)
  let U := 2^(k-2)
  have bp : 0<B := by unfold B;positivity
  have zp : 0<Z := by unfold Z;positivity
  have up : 0<U := by unfold U;positivity
  obtain ⟨pl,pu⟩ := nerine_floor D bp
  obtain ⟨nl,nu⟩ := nerine_floor (q-1) zp
  change p=D/B at pref
  change n=(q-1)/Z at quot
  rw [←pref] at pl pu
  rw [←quot] at nl nu
  have ba : 2^a=4*U*B := by
    unfold U B
    rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_add,show 2+(k-2)+(a-k)=a by omega]
  have kz : 2^l=U*Z := by
    unfold U Z
    rw [←pow_add,show k-2+(m-k)=l by omega]
  have fact : 2^(k+2)=16*U := by
    unfold U
    rw [show (16:ℕ)=2^4 by decide,←pow_add,show 4+(k-2)=k+2 by omega]
  have lower := band.below
  have upper := band.above
  rw [ba,kz] at lower upper
  have qp := (lantana_bound band).1
  have strict : 0<U*Z*B^2 := by positivity
  rw [fact]
  constructor
  · apply lt_of_mul_lt_mul_right _ strict.le
    have s := Nat.mul_le_mul_left (U*Z) (Nat.pow_le_pow_left pl 2)
    have r := Nat.mul_le_mul_right ((4*U*B)^2) (show q≤(n+1)*Z by omega)
    nlinarith only [s,lower,r]
  apply lt_of_mul_lt_mul_right _ strict.le
  have s := Nat.mul_le_mul_left (U*Z) (Nat.pow_le_pow_left pu.le 2)
  have r := Nat.mul_le_mul_right ((4*U*B)^2) (show n*Z+1≤q by omega)
  nlinarith only [s,upper,r]

theorem jsn_high (band : LantanaBand d j a D l q) (shape : j=a+h) (oh : h%2=1)
    (size : k≤a) (pref : p=D/2^(a-k)) :
    endiveDigit (endiveDiff (2^(k+1)) (p+1))=true := by
  have sum := band.sum
  rw [shape,add_comm a h,pow_add] at sum
  have base := endive_floor band.pos sum (by positivity)
  have low := band.low
  have high := band.high
  have first : D/2^a=1 := by
    have up := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^a)).mpr high
    have dn := (Nat.le_div_iff_mul_le (by positivity : 0<2^a)).mpr
      (by simpa using low : 1*2^a≤D)
    omega
  rw [first] at base
  have rem := nerine_cycle h
  have digit := nerine_prefix band.legal a
  have phase : h%4=1 := by
    rcases (show h%4=1 ∨ h%4=3 by omega) with z|z
    · exact z
    rw [z] at rem;omega
  have r := band.sum
  rw [show j=h+k+(a-k) by omega,pow_add] at r
  have fl := endive_floor band.pos r (by positivity)
  have cycle : 2^(h+k) ≡ 2^(k+1) [MOD 15] := by
    unfold Nat.ModEq
    rw [nerine_cycle (h+k),nerine_cycle (k+1),show (h+k)%4=(k+1)%4 by omega]
  rw [←fl,←pref] at cycle
  rw [endive_diff cycle]
  exact endive_digit band.legal (a-k)

def jsnTest (w t k p n : ℕ) : Bool :=
  let c := k+1-t
  decide (p^2<2^(k+2)*(n+1)) && decide (2^(k+2)*n<(p+1)^2) &&
  endiveDigit (endiveDiff (2^(k+1)) (p+1)) &&
  endiveDigit (endiveDiff (2^c*2^t+n) (2^c*(2^w+1)))

theorem jsn_low (H : EndiveRecord e d j h u g m t f x q) (em : w=e%4)
    (xm : (x+1)%4=t%4) (cut : j-x=i+c) (quot : n=(q-1)/2^i) :
    endiveDigit (endiveDiff (2^c*2^t+n) (2^c*(2^w+1)))=true := by
  have dp := H.main.big
  have := nerine_fifteen H.band.legal
  have dm : d%15=1 := by omega
  have mod := congrArg (· % 15) H.main.df
  rw [Nat.mul_mod,dm,one_mul,Nat.mod_mod,Nat.add_mod,nerine_cycle e,←em,←Nat.add_mod] at mod
  have fm : f ≡ 2^w+1 [MOD 15] := mod
  have xp : 2^(x+1) ≡ 2^t [MOD 15] := by
    unfold Nat.ModEq
    rw [nerine_cycle (x+1),nerine_cycle t,xm]
  have hit := (fm.symm.mul_left (2^c)).add_left ((d-1)/2^i)
  rw [nerine_shift H.main cut,←quot] at hit
  rw [endive_diff (hit.trans ((xp.mul_left (2^c)).add_right _))]
  exact endive_digit H.band.legal i

def jsnTop (d j h k : ℕ) := (2^j-d)/2^(j-h-k)
def jsnBottom (q m k : ℕ) := (q-1)/2^(m-k)

theorem jsn_test (H : EndiveRecord e d j h u g m t f x q) (em : w=e%4)
    (small : t≤9) (start : 8≤k) (deep : k≤m) (size : k≤j-h) :
    jsnTest w t k (jsnTop d j h k) (jsnBottom q m k)=true := by
  have sc := H.scale
  have off := H.offset
  have ux := H.ux
  have split := H.main.split
  have lt := H.main.lt
  have grade := H.grade
  have oh := H.odd
  have xm : (x+1)%4=t%4 := by omega
  have cut : j-x=m-k+(k+1-t) := by omega
  have b := jsn_band H.band (show 2≤k by omega) size deep (by omega) rfl rfl
  have a := jsn_high H.band (by omega : j=j-h+h) H.odd size rfl
  have z := jsn_low H em xm cut rfl
  simp only [jsnTest,jsnTop,jsnBottom,b.1,b.2,a,z,decide_true,Bool.and_self]

theorem jsn_child (deep : k+1≤m) :
    ∃ i ∈ [0,1], y/2^(m-(k+1))=2*(y/2^(m-k))+i := by
  have half : y/2^(m-k)=y/2^(m-(k+1))/2 := by
    rw [Nat.div_div_eq_div_mul,←pow_succ,show m-(k+1)+1=m-k by omega]
  rw [half]
  refine ⟨(y/2^(m-(k+1)))%2,?_,by omega⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms jsn_band
#print axioms jsn_high
#print axioms jsn_low
#print axioms jsn_test
#print axioms jsn_child

end FiveSeedForest
