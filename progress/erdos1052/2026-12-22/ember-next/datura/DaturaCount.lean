import DaturaReflect

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ} {W C : ℤ} {f : ℕ → ℤ}

theorem dt_disjoint (S : Finset ℕ) (room : 2*B≤L) :
    (yaPrev S B).card+(yaPrev (dtReflect L S) B).card≤S.card := by
  have sub : yaPrev (dtReflect L S) B ⊆ ((S.filter fun i => ¬ i<B).image (L - ·)) := by
    intro x hx
    obtain ⟨mem,low⟩ := mem_filter.mp hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by omega⟩,eq⟩
  have le := (card_le_card sub).trans card_image_le
  exact (Nat.add_le_add_left le _).trans_eq (card_filter_add_card_filter_not (s:=S) (· < B))

theorem dt_end (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |f i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C f L)
    (size : R=yaSpan e d p) (stop : 28*R*4^k≤L)
    (fit : 7*((k+3)/2)≤4^b ∨ 7*((xerSupport L f).card+1)≤4^b) :
    (k+2)^2≤2*(b+2)*(yaPrev (dtReflect L (xerSupport L f)) (28*R*4^k)).card := by
  have le : 1≤4^k := Nat.one_le_pow _ _ (by decide)
  have low := Nat.mul_le_mul_left (28*R) le
  rw [mul_one] at low
  have room : XerRoom e d p := by unfold XerRoom;unfold yaSpan at size;omega
  obtain ⟨F,sub,nz,marks,rep⟩ := ww_reduce bad room len pos odd bound start coeff dvd
  have inL : F ⊆ range L := fun _ hi => (mem_filter.mp (sub hi)).1
  have lt : F.card < 2^(Nat.log 2 e+1) := by
    have le := card_le_card inL
    rw [card_range] at le
    exact lt_of_le_of_lt (le.trans (ya_length bad len).1) (Nat.lt_pow_succ_log_self (by decide) _)
  have need := dt_local bad len pos bound start (fun i hi => coeff i (mem_range.mp (inL hi))) lt inL nz rep
  rw [←size] at need
  have more : 0<4*R := by unfold yaSpan at size;omega
  have mid := dt_middle marks (by unfold xerSpan;unfold yaSpan at size;omega) more
  have scale : 7*ztScale (4*R) k=28*R*4^k := by unfold ztScale;ring
  have fh : (dtReflect L F).card ≤ (xerSupport L f).card := card_image_le.trans (card_le_card sub)
  have main := zt_reduce more mid need (by rwa [scale] : 7*ztScale (4*R) k≤L) fit fh
  rw [scale] at main
  exact main.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (image_mono (L - ·) sub))))

theorem dt_both (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |f i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C f L)
    (size : R=yaSpan e d p) (stop : 56*R*4^k≤L)
    (fit : 7*((k+3)/2)≤4^b ∨ 7*((xerSupport L f).card+1)≤4^b) :
    (k+2)^2≤(b+2)*(xerSupport L f).card := by
  have room : 2*(28*R*4^k)≤L := by rw [show 2*(28*R*4^k)=56*R*4^k by ring];exact stop
  have ok : 28*R*4^k≤L := by omega
  have a := zt_support bad len pos odd bound start coeff dvd size ok fit
  have z := dt_end bad len pos odd bound start coeff dvd size ok fit
  have le := Nat.mul_le_mul_left (b+2) (dt_disjoint (xerSupport L f) room)
  nlinarith only [a,z,le]

#print axioms dt_disjoint
#print axioms dt_end
#print axioms dt_both

end FiveSeedForest
