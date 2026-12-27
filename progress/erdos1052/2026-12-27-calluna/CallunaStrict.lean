import CallunaAttach

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n d t f a b F G k L : ℕ} {S T W V : Finset ℕ}

theorem cln_strict (D : Data n S) (seed : ArnSeed n S b) (base : 13≤a)
    (lt : a<b) (div : a∣b) (d : ℕ) : clnCost d n S a+d≤clnCost d n S b := by
  obtain ⟨G,eq⟩ := arn_div seed.odd div
  have part : G∣arnU b := by rw [eq];exact dvd_mul_left _ _
  have pos : 0<G := Nat.pos_of_dvd_of_pos (part.trans (arn_factor seed.odd)) (Nat.succ_pos _)
  have clean : ∀ s∈insert 2 S,¬s∣G := fun s m hit => arn_clean seed s m (hit.trans part)
  have sq := (arn_squarefree D seed).1
  have old := arn_strict D seed (by omega : 3≤a) lt div
  have cap := seed.cap
  unfold arnCost arnForest at old
  unfold arnForest at cap
  rw [eq] at cap sq old
  have cop := Nat.coprime_of_squarefree_mul sq
  rw [arn_sum D cap cop] at old
  have inc : forest (ordinary n S) (arnU a*G)⊆arnForest n S b := by
    unfold arnForest
    rw [eq]
  have step : (2^a+1)*(1*G)=2^a*2^(b-a)+1 := by
    rw [one_mul,←pow_add,Nat.add_sub_of_le lt.le,arn_identity seed.odd,eq,
      arn_identity (seed.odd.of_dvd_nat div),mul_assoc]
  exact cln_attach D d lt (fun h => (arn_squarefree D seed).2 (h.trans part))
    pos clean cap cop inc (.inl rfl) step (by omega)

theorem cln_shift (D : Data n S) (seed : ArnSeed n S t) (split : t=5*f+2)
    (qp : (arnU t).Prime) (child : ArnSeed n S f) (low : 3≤f)
    (all : ∀ a : ℕ,a∣f → a%6=1) (d : ℕ) : clnCost d n S f+d≤clnCost d n S t := by
  have sibling := (bto_setup D seed split qp child all).1
  have form : 2^(5*f)+1=33*(arnU f*btoH f) := by
    rw [bto_form D child,arn_identity child.odd]
    ring
  have price : arnU t+1=44*(arnU f*btoH f) := by
    have h := arn_identity seed.odd
    rw [show 2^t=2^(5*f)*2^2 by rw [split,pow_add]] at h
    omega
  have dv : arnU f*btoH f∣arnU t+1 := by rw [price];exact dvd_mul_left _ _
  have pay : 11∣arnU t+1 := by rw [price];exact dvd_mul_of_dvd_left (by decide : 11∣44) _
  have cap := (bto_whole D seed qp dv (arc_paid D (bap_eleven D) pay)).1
  have small : Squarefree (arnU f*btoH f) :=
    sibling.sq.squarefree_of_dvd (by rw [form];exact dvd_mul_left _ _)
  have qo := aph_ordinary D (by omega : 0<t) seed.base.dvd seed.base.clean qp (arn_factor seed.odd)
  have sub : forest (ordinary n S) (arnU f*btoH f)⊆arnForest n S t := by
    intro v vm
    obtain ⟨vo,k,ko,kd,path⟩ := mem_filter.mp vm
    exact mem_filter.mpr ⟨vo,arnU t,qo,dvd_rfl,Relation.ReflTransGen.head ⟨qo,ko,kd.trans dv⟩ path⟩
  have pos := Nat.pos_of_dvd_of_pos (bto_factor D child) (Nat.succ_pos _)
  have step : (2^f+1)*(11*btoH f)=2^f*2^(4*f)+1 := by
    rw [←pow_add,show f+4*f=5*f by omega,bto_form D child]
  exact cln_attach D d (by omega : f<t) (bto_clean D sibling).2 pos (bto_clean D sibling).1 cap
    (Nat.coprime_of_squarefree_mul small) sub (.inr rfl) step (bto_positive D sibling low)

#print axioms cln_strict
#print axioms cln_shift

end FiveSeedForest
