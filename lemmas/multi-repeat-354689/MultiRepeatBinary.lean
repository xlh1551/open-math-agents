import MultiRepeatBudget
namespace MultiRepeat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def binaryChecks : List ((ℕ × ℕ) × ℕ × ℕ) := [
  ((4,23873),373,3),
  ((6,257),1,3),
  ((6,1409),11,5),
  ((9,87041),85,8),
  ((15,65537),1,4),
  ((15,174653441),2665,14),
  ((16,58851329),449,14),
  ((23,167772161),5,23),
  ((24,35601252353),1061,17),
  ((25,469762049),7,23),
  ((28,1067299373057),497,23),
  ((29,2001454759937),233,31),
  ((31,2684354560001),625,25),
  ((37,2748779069441),5,36),
  ((44,1337006139375617),19,44),
  ((48,31525197391593473),7,48),
  ((49,7881299347898369),7,48),
  ((49,112589990684262401),25,48),
  ((54,180143985094819841),5,53),
  ((83,193428131138340667952988161),5,82),
  ((92,643728820428397742947544596481),65,91),
  ((121,467888254516290387262140085218681290753),11,123),
  ((143,3635021467360491572070322078441682925474807809),163,138)]

private def binaryPass (row : (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  let ((_,p),k,t) := row
  decide (3≤t ∧ (residue (2^k) p t+1)%p=0)

private theorem all_binary_pass : binaryChecks.all binaryPass=true := by decide +kernel
private theorem same_rows : binaryChecks.map Prod.fst=certificates := by decide +kernel

theorem binary_exclusion {s p a : ℕ} (c : (s,p)∈certificates) (h : a%8=4) : ¬p∣2^a+1 := by
  obtain ⟨pp,p2⟩ : p.Prime ∧ p≠2 := ⟨(certify c).2.1,(certify c).2.2.1⟩
  rw [←same_rows,List.mem_map] at c
  obtain ⟨⟨pair,k,t⟩,row,eq⟩ := c
  change pair=(s,p) at eq
  subst pair
  have data := List.all_eq_true.mp all_binary_pass _ row
  simp only [binaryPass,decide_eq_true_eq] at data
  have ord := order_at_half pp p2 (test.mpr data.2)
  have powdiv := orderOf_pow_dvd (x:=(2:ZMod p)) k
  push_cast at ord
  rw [ord] at powdiv
  have v : 16∣2^(t+1) := by
    change (2:ℕ)^4∣_
    exact pow_dvd_pow _ (by have := data.1;omega)
  intro dv
  let : Fact p.Prime := ⟨pp⟩
  have neg := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at neg
  have neg1 : (2:ZMod p)^a= -1 := eq_neg_of_add_eq_zero_left neg
  have eq : (2:ZMod p)^(a*2)=1 := by rw [pow_mul,neg1];norm_num
  have := (v.trans powdiv).trans (orderOf_dvd_of_pow_eq_one eq)
  omega

def listed (s : ℕ) : Finset ℕ :=
  ((certificates.filter (fun z => z.1=s)).map Prod.snd).toFinset

theorem listed_iff {s p : ℕ} : p∈listed s ↔ (s,p)∈certificates := by
  simp only [listed,List.mem_toFinset,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩,⟨mem,eq⟩,rfl⟩
    simpa [show a=s by simpa using eq] using mem
  · intro h
    exact ⟨(s,p),⟨h,by simp⟩,rfl⟩

theorem binary_count {a : ℕ} (ha : a%8=4) :
    a.factorization 17+1 ≤ (oddTwos (2^a+1)).card := by
  let u := a/4
  have ua : a=4*u := by dsimp [u];omega
  have ou : Odd u := Nat.odd_iff.mpr (by dsimp [u];omega)
  have un : u≠0 := by have := Nat.odd_iff.mp ou;omega
  have count := tower_budget (x:=16) (by decide) ou
  have ws : oddTwos (16+1)={17} := by decide +kernel
  rw [ws] at count
  have pow : (16:ℕ)^u=2^a := by rw [ua,pow_mul];rfl
  rw [pow] at count
  simp only [Finset.card_singleton,Finset.sum_singleton] at count
  have fac : a.factorization 17=u.factorization 17 := by
    conv_lhs => rw [ua,Nat.factorization_mul (by decide) un,Finsupp.add_apply]
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬17∣4),zero_add]
  omega

/-- All named witnesses lie outside the binary seed. Their contribution adds
to the full 17-adic binary count. -/
theorem separated_count {n s u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ev : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (bin : padicValNat 2 n%8=4) (mem : 354689∈n.primeFactors)
    (hu : Odd u) (ex : n.factorization 354689=2^s*u) :
    (oddTwos (2^(padicValNat 2 n)+1)).card+(listed s).card ≤ (S.filter (fun q => q%3=2)).card := by
  classical
  let a := padicValNat 2 n
  let B := oddTwos (2^a+1)
  let L := listed s
  let T := S.filter (fun q => q%3=2)
  have bn := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have fact : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have base (q : ℕ) (qm : q∈B) : q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣2^a+1 := by
    obtain ⟨⟨q2,qm'⟩,q3⟩ := (Finset.mem_filter.mp qm).imp_left Finset.mem_erase.mp
    exact ⟨Nat.prime_of_mem_primeFactors qm',q2,q3,Nat.dvd_of_mem_primeFactors qm'⟩
  have subB : B⊆T := by
    intro q qm
    obtain ⟨qp,q2,q3,dv⟩ := base q qm
    rw [←fact] at dv
    exact Finset.mem_filter.mpr ⟨repeated h hS ev (source_mem h bn qp q2 dv) q2 q3,q3⟩
  have subL : L⊆T := by
    intro p pm
    obtain ⟨hs,pp,p2,p3,dv,once⟩ := certify (listed_iff.mp pm)
    have mul := hu.nat_add_dvd_pow_add_pow (354689^(2^s)) 1
    simp only [one_pow,←pow_mul,←ex] at mul
    exact Finset.mem_filter.mpr ⟨repeated h hS ev (source_mem h mem pp p2 (dv.trans mul)) p2 p3,p3⟩
  have dis : Disjoint B L := Finset.disjoint_left.mpr fun q qb ql => binary_exclusion (listed_iff.mp ql) bin (base q qb).2.2.2
  have cr := Finset.card_le_card (Finset.union_subset subB subL)
  rw [Finset.card_union_of_disjoint dis] at cr
  exact cr

theorem combined_count {n s u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ev : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (bin : padicValNat 2 n%8=4) (mem : 354689∈n.primeFactors)
    (hu : Odd u) (ex : n.factorization 354689=2^s*u) :
    padicValNat 17 (padicValNat 2 n)+1+(listed s).card ≤ (S.filter (fun q => q%3=2)).card := by
  have v := binary_count bin
  rw [Nat.factorization_def _ (by norm_num : Nat.Prime 17)] at v
  exact (Nat.add_le_add_right v (listed s).card).trans (separated_count h hS ev bin mem hu ex)

#print axioms binary_exclusion
#print axioms combined_count
end MultiRepeat
