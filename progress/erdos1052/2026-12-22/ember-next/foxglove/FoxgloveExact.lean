import FoxgloveLong

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S W P : ℕ}

theorem fox_contradiction (H : FoxShape u x y b S W B)
    (legal : Ivy (d-1)) (odd : Odd d) (le : q≤d)
    (hit : d^2+B ≡ d*q [MOD 4*b*B*(2*B)])
    (adj : P+W=b ∨ b+W=P) (defU : U+b=P+b*W^2) (eq : q=B+1+4*b*U) : False := by
  obtain ⟨Y,Z,val,line,hz⟩ := fox_split H odd eq le hit
  have prod := fox_product H adj defU val line hz
  obtain ⟨A,F,a1,small,four,parts,md⟩ := fox_blocks H adj defU line prod
  have wb := (fox_sizes H).1
  obtain ⟨iy,word,pd⟩ := fox_cuts H legal val parts (by omega) four
  obtain ⟨V,id,link⟩ := fox_reduce H small md
  obtain ⟨_,iv,da⟩ := fox_carry H word (fox_three H adj pd a1) small id
  obtain ⟨_,oy,ws⟩ := fox_parity H adj pd a1 da
  apply fox_runs H iy iv oy ws (X:=b*(1+F)) _ (dvd_mul_right _ _) link
  rw [mul_add,mul_one]
  omega

theorem fox_polynomial (wb : W<b) (wp : 0<W)
    (adj : T+1=2*b*W ∨ 2*b*W+1=T) :
    ∃ P U, (P+W=b ∨ b+W=P) ∧ U+b=P+b*W^2 ∧ T^2=1+4*b*U := by
  have low := Nat.le_mul_of_pos_right b (show 0<W^2 by positivity)
  rcases adj with minus|plus
  · refine ⟨b-W,b*W^2-W,Or.inl (by omega),by omega,?_⟩
    have line : b*W^2-W+W=b*W^2 := by omega
    nlinarith only [minus,congrArg (· ^ 2) minus,congrArg (fun a : ℕ => 4*b*a) line]
  · refine ⟨b+W,b*W^2+W,Or.inr rfl,by omega,?_⟩
    rw [←plus];ring

theorem fox_exact {R : ℤ} (H : EustData e d f a j h u t m q)
    (wide : 8*u+64≤j) (nz : 0<R.natAbs) (eq : (q:ℤ)=2^u+(1-2^t*R)^2) :
    2^u≤2^t*R.natAbs := by
  by_contra! sm
  obtain ⟨k,W,ow,id⟩ := Nat.exists_eq_two_pow_mul_odd nz.ne'
  rw [id] at sm
  obtain ⟨x,y,b,S,F,pw⟩ := fox_shape H.time ow sm
  obtain ⟨T,sq,adj⟩ := eust_square eq
  rw [id,pw] at adj
  obtain ⟨P,U,dir,defU,tt⟩ := fox_polynomial (fox_sizes F).1 ow.pos adj
  have hit := H.high.main
  rw [←H.hu] at hit
  have xy := F.sum
  have dvd : 4*b*2^u*(2*2^u)∣2^j := by
    rw [F.base,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add,←pow_succ',←pow_add]
    exact pow_dvd_pow _ (by omega)
  apply fox_contradiction F H.legal (Nat.odd_iff.mpr H.high.odd) H.high.small
    (hit.of_dvd dvd) dir defU
  rw [sq,tt,add_assoc]

#print axioms fox_contradiction
#print axioms fox_polynomial
#print axioms fox_exact

end FiveSeedForest
