import ZygadenusPositive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zyg_neg_record (bad : PoppyBad e d)
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q 1)
    (res : d%8=1) (ou : u%2=1)
    (large : 2^42<q) (small : q<2^l) (scale : 2*l+4*bayHeight d=e+u+4)
    (odd : Odd e) (op : Odd (g*p)) (dp : d ≡ 1 [MOD g*p]) (er : e+t=2*N)
    (phase : 2^N ≡ 1 [MOD g*p] ∨ 2^N+1 ≡ 0 [MOD g*p]) :
    ZygRecord e d g p u (2^t) 1 (2^(t/2+(u+3)/2)) (2^42) := by
  have big := (quill_facts bad).2.2.1
  have tt : 1≤t := by have := Nat.odd_iff.mp odd;omega
  have hit := kalmia_eight side odd (by omega) res
  obtain ⟨pos,neg⟩ := vls_mod side odd dp er
  obtain ⟨z,hz,md⟩ : ∃ z : ℕ, z<2 ∧ vlsLeft z t u q ≡ vlsRight z t u 1 [MOD g*p] := by
    rcases phase with sig|sig
    · exact ⟨0,by decide,pos sig⟩
    exact ⟨1,by decide,neg sig⟩
  have le : vlsLeft z t u q≤vlsRight z t u 1+2^t*q := by
    have cap : 1≤2^u := Nat.succ_le_of_lt (by positivity)
    have ff := (vls_sum cap ou tt).1
    have fp : 0<2^(t/2+(u+3)/2) := by positivity
    unfold vlsLeft vlsRight
    split <;> omega
  have ans := And.intro md (And.intro (vls_parity tt z u q) le)
  refine ⟨op,q,l,z,large,small,scale,hit,hz,?_⟩
  by_cases h0 : z=0
  · simpa only [vlsLeft,vlsRight,if_pos h0] using ans
  simpa only [vlsLeft,vlsRight,if_neg h0,add_zero,←add_assoc] using ans

theorem zyg_upper_record (bad : PoppyBad e d)
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q (2^u))
    (res : d%8=1) (ou : u%2=1)
    (large : 2^36*2^u<q) (small : q<2^l) (scale : 2*l+4*bayHeight d=e+u+4)
    (odd : Odd e) (op : Odd (g*p)) (dp : d ≡ 1 [MOD g*p]) (er : e+u+i=2*N+k)
    (phase : 2^N ≡ 1 [MOD g*p] ∨ 2^N+1 ≡ 0 [MOD g*p])
    (endpt : i=0 ∨ k=0) (cap : k≤u+35) :
    ZygRecord e d g p u (2^i) (2^k) (2^((i+k)/2+1)) (2^36*2^u) := by
  have big := (quill_facts bad).2.2.1
  have hit := kalmia_eight side odd (by omega) res
  obtain ⟨z,hz,md⟩ := xrh_mod side odd ou dp er phase
  obtain ⟨lt,le⟩ := xrh_exclude large endpt cap z
  have ans := And.intro md (And.intro lt.ne' le)
  refine ⟨op,q,l,z,large,small,scale,hit,hz,?_⟩
  by_cases h0 : z=0
  · simpa only [xrhLeft,xrhRight,if_pos h0,add_comm (2^i*q) (2^((i+k)/2+1))] using ans
  simpa only [xrhLeft,xrhRight,if_neg h0,add_zero,←add_assoc] using ans

theorem zyg_negative (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (per : L=p-1 ∨ ∃ D, WhgPeriod p D L)
    (shift : r+t=m*L) (align : g=1 ∨ g=15 ∧ YblAligned (e+t) p 0) :
    (2*bayWidth d≤e → ZygRecord e d g p u (2^t) 1 (2^(t/2+(u+3)/2)) (2^42)) ∧
    (e<2*bayWidth d → ZygRecord e d g p u (2^(t-u)) (2^(u-t))
      (2^(((t-u)+(u-t))/2+1)) (2^36*2^u)) := by
  obtain ⟨_,N,span,phase⟩ := xrh_phase bad pp fac per m
  have er : e+t=2*N := by omega
  obtain ⟨odd,op,dp,sig⟩ := zyg_phase bad fac phase (t:=0) er align
  constructor
  · intro low
    obtain ⟨q,l,data,_,res,ou,_,large,small,scale⟩ := ybl_low bad dist low
    exact zyg_neg_record bad (Or.inl ⟨rfl,data⟩) res ou large small scale odd op dp er sig
  intro upper
  obtain ⟨q,l,side,_,res,ou,large,small,scale⟩ := zyg_upper bad dist upper
  have ek : e+u+(t-u)=2*N+(u-t) := by omega
  exact zyg_upper_record bad side res ou large small scale odd op dp ek sig (by omega) (by omega)

#print axioms zyg_neg_record
#print axioms zyg_upper_record
#print axioms zyg_negative

end FiveSeedForest
