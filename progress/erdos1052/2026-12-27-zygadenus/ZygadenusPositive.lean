import ZygadenusData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zyg_pos_record (bad : PoppyBad e d)
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (res : d%8=1) (ou : u%2=1) (cp : 0<C)
    (large : W<q) (small : q<2^l) (scale : 2*l+4*bayHeight d=e+u+4)
    (odd : Odd e) (op : Odd (g*p)) (dp : d ≡ 1 [MOD g*p]) (er : e=2*N+t)
    (phase : 2^N ≡ 1 [MOD g*p] ∨ 2^N+1 ≡ 0 [MOD g*p])
    (ne : ∀ z : ℕ, uroLeft z t u q≠uroRight z t u C) :
    ZygRecord e d g p u 1 (2^t*C) (2^(t/2+(u+3)/2)) W := by
  have big := (quill_facts bad).2.2.1
  have ot : t%2=1 := by have := Nat.odd_iff.mp odd;omega
  have hit := kalmia_eight side odd (by omega) res
  obtain ⟨z,hz,md,_⟩ := ybl_mod side odd dp er phase
  have ans := And.intro md (And.intro (ne z) (zyg_cross (q:=q) ou ot cp z))
  refine ⟨op,q,l,z,large,small,scale,hit,hz,?_⟩
  by_cases h0 : z=0
  · simpa only [uroLeft,uroRight,if_pos h0,one_mul,add_comm q (2^(t/2+(u+3)/2))] using ans
  simpa only [uroLeft,uroRight,if_neg h0,one_mul,add_zero,←add_assoc] using ans

theorem zyg_positive (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (per : L=p-1 ∨ ∃ D, WhgPeriod p D L)
    (shift : r=m*L+t) (align : g=1 ∨ g=15 ∧ YblAligned e p t) (cap : 2^t≤2^42+120*p) :
    (2*bayWidth d≤e → ZygRecord e d g p u 1 (2^t) (2^(t/2+(u+3)/2)) (2^42)) ∧
    (e<2*bayWidth d → ZygRecord e d g p u 1 (2^(t+u)) (2^(t/2+(u+3)/2)) (2^36*2^u)) := by
  obtain ⟨oe,N,span,phase⟩ := xrh_phase bad pp fac per m
  have er : e=2*N+t := by omega
  have ot : t%2=1 := by omega
  obtain ⟨odd,op,dp,sig⟩ := zyg_phase bad fac phase er align
  constructor
  · intro low
    obtain ⟨q,l,data,legal,res,ou,room,large,small,scale⟩ := ybl_low bad dist low
    have side : KalmiaSide e d (bayWidth d) (bayHeight d) u q 1 := Or.inl ⟨rfl,data⟩
    have ne : ∀ z : ℕ, uroLeft z t u q≠uroRight z t u 1 := by
      by_cases short : t≤6
      · exact ybl_exclude data legal res ou room large ot short
      exact zyg_large bad dist side fac er (by omega) cap
    simpa only [mul_one] using zyg_pos_record bad side res ou (by decide)
      large small scale odd op dp er sig ne
  intro upper
  obtain ⟨q,l,side,_,res,ou,large,small,scale⟩ := zyg_upper bad dist upper
  rw [pow_add 2 t u]
  refine zyg_pos_record bad side res ou (by positivity) large small scale odd op dp er sig ?_
  by_cases short : t≤6
  · intro z
    have hit := (xrh_exclude (i:=0) (k:=t+u) large (Or.inl rfl) (by omega) z).1.ne'
    simpa only [xrhLeft,xrhRight,uroLeft,uroRight,zero_add,pow_zero,one_mul,
      show (t+u)/2+1=t/2+(u+3)/2 by omega,pow_add 2 t u] using hit
  exact zyg_large bad dist side fac er (by omega) cap

#print axioms zyg_pos_record
#print axioms zyg_positive

end FiveSeedForest
