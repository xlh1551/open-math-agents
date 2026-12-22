import QuercusQuill

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem quercus_polynomial {c : ℤ} (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k)
    (odd : A%2=1) (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)])
    (rp : 16≤R) (pr : A≤R) (kr : 2*k≤R) (qr : 4*(3*(A:ℤ)-c*k).natAbs<R) :
    (Nat.log 2 e)^4<2^44*R^7 := by
  let a := Nat.log 2 R+1
  obtain ⟨ap,rt,_,ar⟩ := quercus_length (a:=a) rp rfl
  by_cases large : 16*a+40≤Nat.log 2 e
  · have words := ivy_words (wattle_ivy H.witness.path)
    exact quercus_power rp rfl (quercus_record bad H words odd res rp ap rt large pr kr qr)
  have low : Nat.log 2 e≤16*R := by omega
  calc
    _ ≤ (16*R)^4 := Nat.pow_le_pow_left low 4
    _ = 16^4*R^4 := mul_pow _ _ _
    _ < 2^44*R^4 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

attribute [local irreducible] quillSamples quillAll in
theorem quercus_rate {c : ℤ} (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k)
    (odd : A%2=1) (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)])
    (rp : 16≤R) (pr : A≤R) (kr : 2*k≤R) (qr : 4*(3*(A:ℤ)-c*k).natAbs<R) :
    324*Nat.log 2 (Nat.log 2 e)≤16888+295*(Nat.log 2 R+1) := by
  let a := Nat.log 2 R+1
  let s := Nat.log 2 e
  obtain ⟨ap,rt,_,_⟩ := quercus_length (a:=a) rp rfl
  by_contra! fail
  change 16888+295*a<324*Nat.log 2 s at fail
  have sq := valerian_growth (by omega : 4≤Nat.log 2 s)
  have sp : 0<s := by
    by_contra! no
    rw [show s=0 by omega,Nat.log_zero_right] at fail
    omega
  have lg := sq.trans (Nat.pow_log_le_self 2 sp.ne')
  have large : 16*a+40≤s := by
    have high : 52≤Nat.log 2 s := by omega
    have le : a≤2*Nat.log 2 s := by omega
    nlinarith
  have words := quill_sample (quinoa_path bad)
  have out : Quercus quillSamples a s :=
    quercus_record (S:=quillSamples) bad H words odd res rp ap rt large pr kr qr
  have val := quercus_quill ap out sp
  omega

#print axioms quercus_polynomial
#print axioms quercus_rate

end FiveSeedForest
