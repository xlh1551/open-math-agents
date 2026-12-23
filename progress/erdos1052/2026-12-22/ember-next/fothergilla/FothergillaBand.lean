import EuonymusBlock

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def fotX (d b i : ℕ) :=
  jsnTop d (bayWidth d) (bayHeight d) (b+i)-31*2^(b+i-4)
def fotZ (q m b i : ℕ) := jsnBottom q m (b+i)-961*2^(b+i-10)
def fotBase (d u b : ℕ) := 2^(b-10)*((d-1)/2^u)

structure FotRun (e d u g m f x q b : ℕ) : Prop where
  bad : PoppyBad e d
  main : EndiveRecord e d (bayWidth d) (bayHeight d) u g m 11 f x q
  w : e%4=3
  start : 56≤b
  depth : b<m
  phase : 4∣b
  heights : bayHeight d%60=1 ∨ bayHeight d%60=13 ∨ bayHeight d%60=37
  low : (q-1)/2^u=961
  before : jsnTop d (bayWidth d) (bayHeight d) b=31*2^(b-4)
  bottom : jsnBottom q m b=961*2^(b-10)
  after : jsnTop d (bayWidth d) (bayHeight d) (b+1)=31*2^(b+1-4)+1

theorem fot_run (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m 11 f x q)
    (w : e%4=3) (start : 56≤m)
    (top : jsnTop d (bayWidth d) (bayHeight d) 56=31*2^52)
    (low : (q-1)/2^u=961) : ∃ b, FotRun e d u g m f x q b := by
  obtain ⟨b,s,lt,ph,p,n,next⟩ := euo_exit bad H w start top
  exact ⟨b,bad,H,w,s,lt,ph,euo_height bad H start top,low,p,n,next⟩

theorem fot_cut (le : l≤b) (dep : b+i≤M) (init : D/2^(M-b)=C*2^(b-l))
    (top : p=D/2^(M-(b+i))) (ex : X=p-C*2^(b+i-l)) :
    p=C*2^(b+i-l)+X ∧ X<2^i := by
  have eq : p/2^i=C*2^(b-l) := by
    rw [top,Nat.div_div_eq_div_mul,←pow_add,show M-(b+i)+i=M-b by omega,init]
  obtain ⟨lo,hi⟩ := nerine_floor p (by positivity : 0<2^i)
  rw [eq,add_mul,one_mul] at hi
  rw [eq] at lo
  have shift : C*2^(b+i-l)=C*2^(b-l)*2^i := by
    rw [mul_assoc,←pow_add,show b-l+i=b+i-l by omega]
  rw [shift] at ex ⊢
  omega

theorem fot_top (H : FotRun e d u g m f x q b) (km : b+i≤m) :
    jsnTop d (bayWidth d) (bayHeight d) (b+i)=31*2^(b+i-4)+fotX d b i ∧
      fotX d b i<2^i :=
  fot_cut (D:=2^bayWidth d-d) (C:=31) (by have := H.start;omega : 4≤b)
    (km.trans (nym_data H.bad H.main).2.1) H.before rfl rfl

theorem fot_bottom (H : FotRun e d u g m f x q b) (km : b+i≤m) :
    jsnBottom q m (b+i)=961*2^(b+i-10)+fotZ q m b i ∧ fotZ q m b i<2^i :=
  fot_cut (D:=q-1) (C:=961) (by have := H.start;omega : 10≤b) km H.bottom rfl rfl

theorem fot_linear {Z : ℕ} (small : (X+1)^2≤128*T)
    (lo : (1984*T+X)^2<4096*T*(961*T+Z+1))
    (hi : 4096*T*(961*T+Z)<(1984*T+X+1)^2) :
    31*X<32*(Z+1) ∧ 32*Z≤31*(X+1) := by
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (128*T))
    nlinarith only [lo,Nat.zero_le (X^2)]
  have h : 32*Z<31*(X+1)+1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (128*T))
    nlinarith only [hi,small]
  omega

theorem fot_bounds (H : FotRun e d u g m f x q b) (km : b+i≤m) (ip : i+3≤b) :
    31*fotX d b i<32*(fotZ q m b i+1) ∧ 32*fotZ q m b i≤31*(fotX d b i+1) := by
  have start := H.start
  have sz := (nym_data H.bad H.main).2.1
  obtain ⟨top,bound⟩ := fot_top H km
  have band := jsn_band H.main.band (by omega : 2≤b+i) (by omega) km (by omega)
    top.symm (fot_bottom H km).1.symm
  have a : 31*2^(b+i-4)=1984*2^(b+i-10) := by
    rw [show b+i-4=6+(b+i-10) by omega,pow_add,←mul_assoc]
    rfl
  have c : 2^(b+i+2)=4096*2^(b+i-10) := by
    rw [show b+i+2=12+(b+i-10) by omega,pow_add]
    rfl
  rw [a,c] at band
  refine fot_linear ?_ band.1 band.2
  apply (Nat.pow_le_pow_left (show fotX d b i+1≤2^i by omega) 2).trans
  rw [←pow_mul,show 128=(2:ℕ)^7 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fot_low (H : FotRun e d u g m f x q b) (km : b+i≤m) :
    (d-1)/2^(m-(b+i))=2^i*fotBase d u b+fotZ q m b i := by
  have start := H.start
  have ux := H.main.ux
  have off := H.main.offset
  have base := cms_shift H.main
  rw [H.low] at base
  have lift := congrArg (2^(b+i-10)*·) base
  rw [mul_add,mul_add,mul_comm _ 961] at lift
  have low := nerine_shift H.main.main
    (show bayWidth d-x=m-(b+i)+(b+i-10) by omega)
  have bot := (fot_bottom H km).1
  unfold jsnBottom at bot
  rw [bot] at low
  unfold fotBase
  rw [←mul_assoc,←pow_add,show i+(b-10)=b+i-10 by omega]
  omega

theorem fot_base (H : FotRun e d u g m f x q b) :
    (d-1)/2^(m-b)=fotBase d u b := by
  have eq := fot_low H (i:=0) (by have := H.depth;omega)
  simpa only [add_zero,pow_zero,one_mul,fotZ,H.bottom,Nat.sub_self] using eq

theorem fot_primes (H : FotRun e d u g m f x q b) :
    11∣fotBase d u b ∧ 13∣fotBase d u b := by
  have start := H.start
  have lg := H.main.large
  have gap : 2^11∣fotBase d u b :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 11≤b-10)) _
  refine ⟨ursinia_eleven H.bad (fot_base H) ((pow_dvd_pow 2 (by decide : 9≤11)).trans gap),?_⟩
  exact ursinia_gap H.bad (by decide) (by decide) (by omega) (by decide +kernel)
    (fot_base H) gap

theorem fot_avoid (H : FotRun e d u g m f x q b) (km : b+i≤m) (pp : p.Prime)
    (oddp : p≠2) (small : p≤41) (dv : p∣fotBase d u b) : ¬p∣fotZ q m b i+1 := by
  have height := (nym_data H.bad H.main).1
  have no := saffron_avoid H.bad pp oddp (by omega : p<2^bayHeight d-1) (m-(b+i))
  rw [fot_low H km,add_assoc] at no
  exact fun hit => no (dvd_add (dvd_mul_of_dvd_right dv _) hit)

theorem fot_digits (H : FotRun e d u g m f x q b) (km : b+i≤m) :
    endiveDigit ((2^i-1-fotX d b i)%15)=true ∧ endiveDigit (fotZ q m b i%15)=true := by
  have sz := (nym_data H.bad H.main).2.1
  have start := H.start
  have dv := H.phase
  obtain ⟨top,bound⟩ := fot_top H km
  have high := jsn_high H.main.band (by omega : bayWidth d=bayWidth d-bayHeight d+bayHeight d)
    H.main.odd (km.trans sz) (rfl : jsnTop d (bayWidth d) (bayHeight d) (b+i)=_)
  have cycle : 2^(b+i-4) ≡ 2^i [MOD 15] := by
    unfold Nat.ModEq
    rw [nerine_cycle (b+i-4),nerine_cycle i,show (b+i-4)%4=i%4 by omega]
  have eq : 2^i-1-fotX d b i+(jsnTop d (bayWidth d) (bayHeight d) (b+i)+1) ≡
      2^(b+i+1) [MOD 15] := by
    rw [top,show b+i+1=b+i-4+5 by omega,pow_add]
    unfold Nat.ModEq at cycle ⊢
    omega
  rw [endive_diff eq] at high
  have low := endive_digit H.main.band.legal (m-(b+i))
  rw [fot_low H km] at low
  have ym := cms_low H.main H.w.symm
  rw [H.low] at ym
  have ym' : (d-1)/2^u ≡ 0 [MOD 15] := ym.symm
  have zm := (ym'.mul_left (2^(b-10))).mul_left (2^i)
  rw [mul_zero,mul_zero] at zm
  have lm := zm.add_right (fotZ q m b i)
  rw [zero_add] at lm
  unfold Nat.ModEq at lm
  unfold fotBase at low
  rw [lm] at low
  exact ⟨high,low⟩

theorem fot_end (H : FotRun e d u g m f x q b) (last : b+i=m) :
    m%12=9 ∧ fotZ q m b i%8=0 ∧ 2≤fotZ q m b i%7 := by
  have start := H.start
  have heights := H.heights
  have test := cms_end H.bad H.main (rfl : bayHeight d%60=_) H.w.symm
  simp only [cmsEnd,xanEnd,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨_,mm⟩,_⟩,eight⟩,squares⟩,six⟩ := test
  have m12 : m%12=9 := by omega
  have bot := (fot_bottom H last.le).1
  rw [last] at bot
  have zero : 8∣961*2^(m-10) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3≤m-10)) _
  refine ⟨m12,by omega,?_⟩
  have sq := List.all_eq_true.mp squares 7 (by decide)
  rw [bot,nymSquare,List.any_eq_true] at sq
  obtain ⟨z,hz,eq⟩ := sq
  rw [List.mem_range] at hz
  rw [beq_iff_eq] at eq
  have cycle : 2^3 ≡ 1 [MOD 7] := by decide
  have a := wei_reduce cycle (show 2=(m-10)%3 by omega)
  have c := wei_reduce cycle (show 2=(m+2*(bayHeight d%60))%3 by omega)
  have r := wei_reduce cycle (show 1=(m+1-11+2)%3 by omega)
  have n := (((a.mul_left 961).add (Nat.mod_modEq (fotZ q m b i) 7).symm).add_right 1)
  have hit := (r.add_left (z^2)).symm.trans ((show _ ≡ _ [MOD 7] from eq).trans
    ((n.pow 2).add (c.mul n)))
  by_contra! sm
  rcases (show fotZ q m b i%7=0 ∨ fotZ q m b i%7=1 by omega) with h|h <;>
    rw [h] at hit <;> interval_cases z <;> revert hit <;> decide

theorem fot_high (H : FotRun e d u g m f x q b) (km : b+i≤m)
    (hl : l=bayHeight d%60) (rb : r=(b-4)%60) :
    nymHigh l (4+r+i) (31*2^(r+i)+fotX d b i)=true := by
  have start := H.start
  have test := nym_high H.bad H.main hl km
  rw [(fot_top H km).1,nymHigh,List.all_eq_true] at test
  rw [nymHigh,List.all_eq_true]
  intro p hp
  have cycle : 2^60 ≡ 1 [MOD p] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have low := (wei_reduce cycle rb).mul_right (2^i)
  rw [←pow_add,←pow_add,show b-4+i=b+i-4 by omega] at low
  have high := (wei_reduce cycle rb).mul_right (2^(l+4+i))
  rw [←pow_add,←pow_add,show b-4+(l+4+i)=l+(b+i) by omega,
    show r+(l+4+i)=l+(4+r+i) by omega] at high
  have shift := (low.mul_left 31).add_right (fotX d b i)
  unfold Nat.ModEq at shift high
  rw [←shift,←high]
  exact test p hp

#print axioms fot_run
#print axioms fot_cut
#print axioms fot_top
#print axioms fot_bottom
#print axioms fot_linear
#print axioms fot_bounds
#print axioms fot_low
#print axioms fot_base
#print axioms fot_primes
#print axioms fot_avoid
#print axioms fot_digits
#print axioms fot_end
#print axioms fot_high

end FiveSeedForest
