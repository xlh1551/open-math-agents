import KolkwitziaWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ → ℕ}

def KolSpan (P Q : ℕ → ℕ) (b r : ℕ) : Prop :=
  P (b+r)=2^r*P b+(2^r-1) ∧ Q (b+r)=2^r*Q b

theorem kol_extend (span : KolSpan P Q b r) (go : KolStep P Q (b+r)) :
    KolSpan P Q b (r+60) := by
  have pos : 0<(2:ℕ)^r := by positivity
  have eq := Nat.sub_add_cancel (show 1≤2^r by omega)
  unfold KolSpan
  rw [←add_assoc,go.1,go.2,span.1,span.2,pow_add]
  constructor
  · rw [add_mul,show 2^r*P b*2^60=2^r*2^60*P b by ring]
    omega
  ring

theorem kol_search (H : KolWords e d N P Q) (align : 60∣b)
    (room : b+r≤N) (pos : 0<r) (dvd : 60∣r) (span : KolSpan P Q b r)
    (bound : N-(b+r)≤w) :
    ∃ n, 0<n ∧ 60∣n ∧ b+n≤N ∧ KolSpan P Q b n ∧
      (b+n=N ∨ (b+n+60≤N ∧ KolStep Q P (b+n))) := by
  have fin := H.endpt
  induction w generalizing r with
  | zero => exact ⟨r,pos,dvd,room,span,Or.inl (by omega)⟩
  | succ w ih =>
    by_cases last : b+r=N
    · exact ⟨r,pos,dvd,room,span,Or.inl last⟩
    have fits : b+r+60≤N := by omega
    rcases H.blocks (b+r) (by omega) (by omega) with go|stop
    · exact ih (r:=r+60) (by omega) (by omega) (by omega) (kol_extend span go) (by omega)
    exact ⟨r,pos,dvd,room,span,Or.inr ⟨fits,stop⟩⟩

theorem kol_run (H : KolWords e d N P Q) (align : 1260∣b)
    (room : b<N) (prior : 2^60∣P b) (first : KolStep P Q b) :
    ∃ n, 0<n ∧ 1260∣n ∧ b+n≤N ∧ KolSpan P Q b n ∧
      (b+n=N ∨ (b+n+60≤N ∧ KolStep Q P (b+n))) := by
  have fin := H.endpt
  have span : KolSpan P Q b 60 := by
    unfold KolSpan
    rw [first.1,first.2,mul_comm (P b),mul_comm (Q b)]
    exact ⟨rfl,rfl⟩
  obtain ⟨n,np,nd,le,sp,stop⟩ := kol_search H (by omega : 60∣b)
    (by omega) (by decide) (dvd_refl 60) span (le_refl _)
  refine ⟨n,np,?_,le,sp,stop⟩
  rcases stop with last|⟨fits,flip⟩
  · omega
  have run : JncRun e d (P b) 60 n 60 := by
    refine ⟨H.bad,H.left _ room.le,prior,?_⟩
    obtain ⟨j,out⟩ := H.left _ fits
    rw [flip.2,sp.1,mul_comm _ (2^60)] at out
    exact ⟨j,out⟩
  exact jnc_tile run H.large le_rfl le_rfl nd

theorem kol_pair (H : KolWords e d N P Q) (room : b+r+l≤N)
    (prior : 2^k∣P b) (run : KolSpan P Q b r) (flip : KolSpan Q P (b+r) l) :
    JncRun e d (P b) k r l := by
  refine ⟨H.bad,H.left _ (by omega),prior,?_⟩
  obtain ⟨j,out⟩ := H.left _ room
  rw [flip.2,run.1] at out
  exact ⟨j,out⟩

#print axioms kol_extend
#print axioms kol_search
#print axioms kol_run
#print axioms kol_pair

end FiveSeedForest
