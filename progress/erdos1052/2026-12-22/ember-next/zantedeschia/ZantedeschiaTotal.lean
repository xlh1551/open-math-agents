import ZantedeschiaShell

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ}

def ztBank (f : ℕ → ℕ) (d n : ℕ) := ∑ i ∈ range d, f (n-i)

theorem zt_bank (f : ℕ → ℕ) (d n : ℕ) :
    ztBank f d (n+1)+f (n+1-d) = ztBank f d n+f (n+1) := by
  unfold ztBank
  rw [←sum_range_succ,sum_range_succ']
  simp only [Nat.add_sub_add_right,Nat.sub_zero]

theorem zt_bank_max {f : ℕ → ℕ} (mono : Monotone f) (d n : ℕ) :
    ztBank f d n ≤ d*f n := by
  unfold ztBank
  apply le_trans (b:=∑ _i ∈ range d, f n)
  · exact sum_le_sum fun i _ => mono (Nat.sub_le n i)
  simp

theorem zt_accumulate {f : ℕ → ℕ} (mono : Monotone f)
    (step : ∀ i<n, i+2+f (i+1-d)+f (i+1-2)≤f (i+1)+f (i+1)) :
    n*(n+3)≤2*(d+2)*f n := by
  have all : ∀ w≤n, w*(w+3)≤2*(ztBank f d w+ztBank f 2 w) := by
    intro w
    induction w with
    | zero => intro; simp
    | succ w ih =>
      intro hw
      have recu := ih (by omega)
      have a := zt_bank f d w
      have b := zt_bank f 2 w
      have h := step w hw
      rw [show (w+1)*(w+1+3)=w*(w+3)+2*(w+2) by ring]
      omega
  have h := all n le_rfl
  have a := zt_bank_max mono d n
  have b := zt_bank_max mono 2 n
  rw [show 2*(d+2)*f n=2*(d*f n+2*f n) by ring]
  omega

def ztC (S : Finset ℕ) (R k : ℕ) := (yaPrev S (ztCut R k)).card

theorem zt_cmono (S : Finset ℕ) (R : ℕ) : Monotone (ztC S R) := by
  have mono : Monotone (ztCut R) := by
    intro i j h
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact Nat.mul_le_mul_left 7 (zt_mono R (by omega : i≤j))
  intro i j h
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,b.trans_le (mono h)⟩

theorem zt_diff (S : Finset ℕ) (R k d : ℕ) :
    (ztWindow S (ztCut R (k+1-d)) (ztScale R k)).card + ztC S R (k+1-d) = ztC S R (k+1) := by
  let G := ztScale R k
  let U := ztCut R (k+1-d)
  have le : U≤7*G := by
    by_cases a : d≤k
    · unfold U
      rw [show k+1-d=(k-d)+1 by omega,ztCut]
      exact Nat.mul_le_mul_left _ (zt_mono _ (Nat.sub_le _ _))
    unfold U
    rw [show k+1-d=0 by omega,ztCut]
    omega
  have sub : yaPrev S U ⊆ yaPrev S (7*G) := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,b.trans_le le⟩
  have eq : ztWindow S U G=yaPrev S (7*G) \ yaPrev S U := by
    ext i
    simp only [ztWindow,yaPrev,mem_sdiff,mem_filter]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨⟨a,c⟩,fun x => (not_lt_of_ge b) x.2⟩
    rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,le_of_not_gt (fun t => c ⟨a,t⟩),b⟩
  change (ztWindow S U G).card+(yaPrev S U).card=(yaPrev S (7*G)).card
  rw [eq,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]

theorem zt_total (pos : 0<R) (mid : YaMiddle L R S) (need : YaLocal L R S)
    (stop : 7*ztScale R k≤L) (fit : 7*((k+3)/2)≤4^d ∨ 7*(S.card+1)≤4^d) :
    (k+2)^2≤2*(d+2)*(yaPrev S (7*ztScale R k)).card := by
  have step : ∀ i<k+1, i+2+ztC S R (i+1-d)+ztC S R (i+1-2)≤
      ztC S R (i+1)+ztC S R (i+1) := by
    intro i hi
    have le := zt_mono R (by omega : i≤k)
    have cap := zt_shell pos mid need (by omega : 7*ztScale R i≤L)
      (by omega : 7*((i+3)/2)≤4^d ∨ 7*(S.card+1)≤4^d)
    have a := zt_diff S R i d
    have b := zt_diff S R i 2
    omega
  have bound := zt_accumulate (zt_cmono S R) step
  exact le_trans (by nlinarith : (k+2)^2≤(k+1)*(k+1+3)) bound

variable {W C : ℤ} {c : ℕ → ℤ}

theorem zt_reduce (pos : 0<R) (mid : YaMiddle L R S) (need : YaLocal L R S)
    (stop : 7*ztScale R k≤L) (fit : 7*((k+3)/2)≤4^b ∨ 7*(r+1)≤4^b)
    (le : S.card≤r) :
    (k+2)^2≤2*(b+2)*(yaPrev S (7*ztScale R k)).card :=
  zt_total pos mid need stop (by omega)

theorem zt_support (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |c i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C c L)
    (size : R=yaSpan e d p) (stop : 28*R*4^k≤L)
    (fit : 7*((k+3)/2)≤4^b ∨ 7*((xerSupport L c).card+1)≤4^b) :
    (k+2)^2≤2*(b+2)*(yaPrev (xerSupport L c) (28*R*4^k)).card := by
  have le : 1≤4^k := Nat.one_le_pow _ _ (by decide)
  have low := Nat.mul_le_mul_left (28*R) le
  rw [mul_one] at low
  have room : XerRoom e d p := by unfold XerRoom;unfold yaSpan at size;omega
  obtain ⟨F,sub,mid,need⟩ := ya_support bad room len pos odd bound start coeff dvd
  rw [←size] at mid need
  have scale : 7*ztScale (4*R) k=28*R*4^k := by unfold ztScale;ring
  have more : 0<4*R := by unfold yaSpan at size;omega
  have main := zt_reduce more mid need (by rwa [scale] : 7*ztScale (4*R) k≤L)
    fit (card_le_card sub)
  rw [scale] at main
  exact main.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub)))

#print axioms zt_bank
#print axioms zt_bank_max
#print axioms zt_accumulate
#print axioms zt_cmono
#print axioms zt_diff
#print axioms zt_total

#print axioms zt_reduce
#print axioms zt_support

end FiveSeedForest
