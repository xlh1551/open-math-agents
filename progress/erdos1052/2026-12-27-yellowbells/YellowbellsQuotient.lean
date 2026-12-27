import YellowbellsResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def YblAligned (e p t : ℕ) : Prop :=
  ∃ N : ℕ, e=2*N+t ∧ 4∣N ∧ 2^N ≡ 1 [MOD p]

theorem ybl_data (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (ot : t%2=1) (cap : t≤35) (width : e<2*bayWidth d ∨ u≤39) :
    ∃ q C l, KalmiaSide e d (bayWidth d) (bayHeight d) u q C ∧ d%8=1 ∧ u%2=1 ∧
      q<2^l ∧ 2*l+4*bayHeight d=e+u+4 ∧ (e<2*bayWidth d → C=2^u) ∧
      ∀ s : ℕ, uroRight s t u C<uroLeft s t u q ∧ uroLeft s t u q≤uroRight s t u C+q := by
  rcases lt_or_ge e (2*bayWidth d) with upper|low
  · have keep := bad
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    subst u
    obtain ⟨q,C,l,side,res,legal,ou,scale,small⟩ := dill_data D free fail
    have ht := fern_candidate D free
    let v := elmDistance (padicValNat 2 n) (2*bayWidth d)
    have ce : C=2^v := by
      rcases side with ⟨_,lo⟩|⟨eq,_⟩
      · have := lo.split
        omega
      exact eq
    subst C
    have sc : 2*l+4*bayHeight d=padicValNat 2 n+v+4 := by unfold v;omega
    have large := xrh_upper keep rfl side res legal sc upper
    refine ⟨q,2^v,l,side,res,ou,small,sc,fun _ => rfl,?_⟩
    intro s
    have hit := xrh_exclude (i:=0) (k:=t+v) large (Or.inl rfl) (by omega) s
    have half : (t+v)/2+1=t/2+(v+3)/2 := by unfold v;omega
    change uroRight s t v (2^v)<uroLeft s t v q ∧ uroLeft s t v q≤uroRight s t v (2^v)+q
    simpa only [xrhLeft,xrhRight,uroLeft,uroRight,zero_add,pow_zero,one_mul,half,pow_add 2 t v] using hit
  obtain ⟨q,l,data,_,res,ou,_,large,small,scale⟩ := ybl_low bad dist low
  exact ⟨q,1,l,Or.inl ⟨rfl,data⟩,res,ou,small,scale,by omega,
    ybl_order large ou ot (by omega) cap⟩

theorem ybl_scale (bad : PoppyBad e d) (fac : e=p*r)
    (scale : 2*l+4*bayHeight d=e+u+4) (small : p*c<2^l) :
    4096*c^2*p<2^u*r := by
  have large := (quill_facts bad).2.2.1
  have miss := (quill_facts bad).2.2.2.2.1
  have cap : 12+l*2≤u+Nat.log 2 e := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  calc
    p*(4096*c^2*p) = 2^12*(p*c)^2 := by ring
    _ < 2^12*(2^l)^2 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left small (by decide)) (by positivity)
    _ = 2^(12+l*2) := by rw [←pow_mul,←pow_add]
    _ ≤ 2^(u+Nat.log 2 e) := Nat.pow_le_pow_right (by decide) cap
    _ ≤ 2^u*e := by rw [pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
    _ = p*(2^u*r) := by rw [fac];ring

theorem ybl_quotient (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (per : L=p-1 ∨ ∃ D, WhgPeriod p D L)
    (shift : r=m*L+t) (cap : t≤35) (width : e<2*bayWidth d ∨ u≤39) :
    ∃ c : ℕ, 0<c ∧ 4096*c^2*p<2^u*r ∧ 2∣c ∧
      ((e<2*bayWidth d ∨ 3≤t) → 8∣c) ∧ (3≤u → p%4=1 → 6≤c) ∧
      (YblAligned e p t → 15∣c) := by
  obtain ⟨oe,N,span,phase⟩ := xrh_phase bad pp fac per m
  have er : e=2*N+t := by omega
  have ot : t%2=1 := by omega
  obtain ⟨q,C,l,side,res,ou,small,scale,upper,order⟩ := ybl_data bad dist ot cap width
  obtain ⟨odd,op,dp,dm,cop⟩ := ybl_dmod bad fac
  obtain ⟨s,_,md,plus⟩ := ybl_mod side odd dp er phase
  obtain ⟨lt,le⟩ := order s
  obtain ⟨c,hc,eq⟩ := hlsPrior_jade_difference lt md.symm
  have bound := ybl_scale (c:=c) bad fac scale (by omega)
  have large := (quill_facts bad).2.2.1
  have kind : C=1 ∨ C=2^u := by rcases side with ⟨eq,_⟩|⟨eq,_⟩ <;> omega
  have hit := kalmia_eight side odd (by omega) res
  obtain ⟨even,eight,six⟩ := ybl_residue ou ot hit kind op hc eq
  refine ⟨c,hc,bound,even,fun h => eight (h.imp_left upper),six,?_⟩
  rintro ⟨M,em,four,sig⟩
  rw [show M=N by omega] at four sig
  exact ybl_fifteen side odd dm er cop eq (plus sig) four

#print axioms ybl_data
#print axioms ybl_scale
#print axioms ybl_quotient

end FiveSeedForest
