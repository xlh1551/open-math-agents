import YaconIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

section
variable {W C Z : ℤ} {S : Finset ℕ} {f : ℕ → ℤ}

theorem ya_cast (bad : PoppyBad e d) (stop : k≤bayWidth d-bayHeight d)
    (dvd : (2:ℤ)^k∣W*((2^bayWidth d-d:ℕ):ℤ)-(C+Z)) :
    let u := elmDistance e (2*bayWidth d)+Nat.log 2 e
    ∃ (l : ℕ) (Q Y : ℤ), CrocusBase (bayWidth d) l u (bayWidth d-bayHeight d) ((2^bayWidth d-d:ℕ):ℤ) Q Y ∧
      (2:ℤ)^k∣2^l*Z^2+(2^(l+1)*C+W*Q)*Z+(2^l*C^2+W*Q*C+W^2*Y) := by
  obtain ⟨n,F,D,free,rfl,fail⟩ := bad
  obtain ⟨q,K,m,side,_,_,ou,scale,sm⟩ := dill_data D free fail
  obtain ⟨l,_,base⟩ := xer_cast side rfl (by omega) fail sm scale
  have hj : k≤bayWidth d := by omega
  have h₁ := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) hj) (q:ℤ)) (W^2)
  have h₂ := dvd_mul_of_dvd_left dvd
    (2^l*(W*((2^bayWidth d-d:ℕ):ℤ)+(C+Z))+W*q)
  rw [←base.main] at h₁
  refine ⟨l,q,K,base,?_⟩
  convert dvd_sub h₁ h₂ using 1 <;> try rfl
  rw [pow_succ]
  ring

def YaLocal (L R : ℕ) (S : Finset ℕ) : Prop :=
  ∀ H ∈ S, ∀ T : ℕ, R≤T → 3*T≤H → H+3*T≤L →
    (∃ x ∈ S, H+T≤x ∧ x<H+3*T) ∨
    ∃ i ∈ S, ∃ j ∈ S, i<H ∧ j<H ∧ H+T≤ i+j ∧ i+j<H+3*T

theorem ya_local (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i ∈ S, |f i|≤2^p) (few : S.card<2^(Nat.log 2 e+1))
    (nz : WwNonzero S (wwValue f))
    (rep : (2:ℤ)^L ∣ W*((2^bayWidth d-d:ℕ):ℤ)-(C+∑ i ∈ S, wwValue f i)) :
    YaLocal L (4*yaSpan e d p) S := by
  intro H hh T le high stop
  by_contra no
  have gap : ∀ i ∈ S, ¬(H+T≤ i ∧ i<H+3*T) := fun i hi h => no (.inl ⟨i,hi,h⟩)
  have pair : ∀ i ∈ yaPrev S H, ∀ j ∈ yaPrev S H, ¬(H+T≤ i+j ∧ i+j<H+3*T) := by
    intro i hi j hj eq
    obtain ⟨ii,il⟩ := mem_filter.mp hi
    obtain ⟨jj,jl⟩ := mem_filter.mp hj
    exact no (.inr ⟨i,ii,j,jj,il,jl,eq⟩)
  have val := ya_split stop rep gap
  obtain ⟨l,Q,Y,orig,total⟩ := ya_cast bad (stop.trans_eq len) val
  have ll := orig.left
  have sm := orig.small
  have base := orig.right
  have sub : yaPrev S H ⊆ S := filter_subset _ _
  have localSize := fun i (hi : i ∈ yaPrev S H) => coeff i (sub hi)
  have cc := ww_coeffs ll sm base bound start start start
  obtain ⟨N,tiny,pre⟩ := ya_prefix (R:=yaSpan e d p) ((card_le_card sub).trans_lt few)
    (fun _ hi => (mem_filter.mp hi).2) pair cc.2.2
    (fun i hi => (ww_coeffs ll sm base bound start (localSize i hi) start).2.1)
    (fun i hi j hj => (ww_coeffs ll sm base bound start (localSize i hi) (localSize j hj)).1)
    (by unfold yaSpan;omega)
  have tp : 0<T := by unfold yaSpan at le;omega
  have ne := nz (yaNext S H T) (filter_subset _ _) ⟨H,mem_filter.mpr ⟨hh,le_rfl,by omega⟩⟩
  obtain ⟨dv,size⟩ := ya_block few coeff H T
  have id := ya_identity high dv val total pre
  exact ya_discriminant orig (Nat.sub_le _ _) (by unfold yaSpan;omega) le (by omega)
    (mul_ne_zero ne (by omega)) (dvd_mul_of_dvd_left dv _)
    ((crocus_prod size bound).trans (crocus_pow (by unfold yaSpan;omega)))
    (by rwa [abs_neg]) id
end

variable {W C : ℤ} {c : ℕ → ℤ}

def YaMiddle (L R : ℕ) (S : Finset ℕ) : Prop :=
  ∀ T : ℕ, R≤T → 6*T≤L → ∃ x ∈ S, 2*T≤x ∧ x<6*T

theorem ya_support (bad : PoppyBad e d) (room : XerRoom e d p) (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |c i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C c L) :
    ∃ S ⊆ xerSupport L c, YaMiddle L (4*yaSpan e d p) S ∧ YaLocal L (4*yaSpan e d p) S := by
  obtain ⟨F,sub,nz,mark,rep⟩ := ww_reduce bad room len pos odd bound start coeff dvd
  refine ⟨F,sub,fun T le stop => ww_middle mark (by unfold xerSpan;unfold yaSpan at le;omega) stop,?_⟩
  have inL : F ⊆ range L := fun _ hi => (mem_filter.mp (sub hi)).1
  have lt : F.card < 2^(Nat.log 2 e+1) := by
    have le := card_le_card inL
    rw [card_range] at le
    exact lt_of_le_of_lt (le.trans (ya_length bad len).1) (Nat.lt_pow_succ_log_self (by decide) _)
  exact ya_local bad len pos bound start (fun i hi => coeff i (mem_range.mp (inL hi))) lt nz rep

#print axioms ya_cast
#print axioms ya_local
#print axioms ya_support

end FiveSeedForest
