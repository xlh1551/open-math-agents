import YellowbellsExclusion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem ybl_dmod (bad : PoppyBad e d) (fac : e=p*r) :
    Odd e ∧ Odd p ∧ d ≡ 1 [MOD p] ∧ d ≡ 1 [MOD 15] ∧ p.Coprime 15 := by
  have dp := (quill_facts bad).1.pos
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have oe := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have op := (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).1
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  obtain ⟨de,df,_⟩ := jade_small_mod dv dp
  have dvd : p∣padicValNat 2 n := ⟨r,fac⟩
  refine ⟨odd,op,de.of_dvd dvd,df,?_⟩
  have three : ¬3∣p := fun h => (show ¬3∣padicValNat 2 n by omega) (h.trans dvd)
  have five : ¬5∣p := fun h => no_five_index D (h.trans dvd)
  rw [show (15:ℕ)=3*5 by decide,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr three).symm,
    (Nat.prime_five.coprime_iff_not_dvd.mpr five).symm⟩

theorem ybl_mod (side : KalmiaSide e d j h u q C) (odd : Odd e)
    (dp : d ≡ 1 [MOD p]) (er : e=2*N+t)
    (phase : 2^N ≡ 1 [MOD p] ∨ 2^N+1 ≡ 0 [MOD p]) :
    ∃ s : ℕ, s<2 ∧ uroLeft s t u q ≡ uroRight s t u C [MOD p] ∧
      (2^N ≡ 1 [MOD p] → s=0) := by
  obtain ⟨pos,neg⟩ := uro_shift_mod side odd dp er
  by_cases plus : 2^N ≡ 1 [MOD p]
  · exact ⟨0,by decide,pos plus,fun _ => rfl⟩
  exact ⟨1,by decide,neg (phase.resolve_left plus),fun h => (plus h).elim⟩

theorem ybl_lower (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (low : 2*bayWidth d≤e) (pp : p.Prime) (fac : e=p*r)
    (per : L=p-1 ∨ ∃ D, WhgPeriod p D L) (shift : r=m*L+t)
    (cap : t≤6) (du : u≤Nat.log 2 p+K) (dt : t≤Nat.log 2 p+K)
    (fail : e+u+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    t%2=1 ∧ ∃ q, KalmiaSide e d (bayWidth d) (bayHeight d) u q 1 ∧
      ∃ s : ℕ, s<2 ∧ UroSigned K p (uroLeft s t u q) (uroRight s t u 1) := by
  obtain ⟨oe,N,span,phase⟩ := xrh_phase bad pp fac per m
  have er : e=2*N+t := by omega
  have ot : t%2=1 := by omega
  obtain ⟨q,l,data,legal,res,ou,room,large,small,scale⟩ := ybl_low bad dist low
  have side : KalmiaSide e d (bayWidth d) (bayHeight d) u q 1 := Or.inl ⟨rfl,data⟩
  obtain ⟨odd,_,dp,_⟩ := ybl_dmod bad fac
  obtain ⟨s,hs,md,_⟩ := ybl_mod side odd dp er phase
  have ne := ybl_exclude data legal res ou room large ot cap s
  have bound : q<8*(p*2^K) := calc
    q < 2^l := small
    _ ≤ 2^(Nat.log 2 p+K+3) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 8*2^(Nat.log 2 p+K) := by rw [pow_add,mul_comm];rfl
    _ ≤ 8*(p*2^K) := Nat.mul_le_mul_left _ (vls_power pp le_rfl)
  obtain ⟨hx,hy⟩ := vls_positive_size side pp ou ot bound du dt (Or.inl low) s
  exact ⟨ot,q,side,s,hs,vls_difference md ne hx hy⟩

#print axioms ybl_dmod
#print axioms ybl_mod
#print axioms ybl_lower

end FiveSeedForest
