import FiveNoFiveBlockConsequences
namespace FiveNoFive
open Finset
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

-- Twice the product of the possible small ordinary primes, omitting 13.
private def elevenPool : ℕ := 724268989663517465784121813080549737420825653492365960293918644848781295455908002263777331891688556112201167246353103403649398632823897077385029323186362480991524006879688694950735883727296728965142195026086102728383219949267745895916294062674216889979356173186343792229987062522954279692023618254078699634127131214958937274419152868316237913448222658366818464631062396320658172706241221170134201108085379409241826607100332368543322329714287145454157832166301223044674777515694767672976356549668756333234229722075806965764133233010246168819515113897510328361851929285148285983467883902174744787788978723858704675030794323045780224118649348409981219878898624667666809380712017831454533255219795938169604480650457985217740666963978811679517558894005164048298790471075767544435691302622512255187053651808895249276714327861730129149152860062338731889523410285531621497835069625789849607167390763339919401469080964972449829689019091701005523743214934385301706448015037311162068611763484431234084558835938324201364780858761231236083910925729822445059124678117623827747049533688730194107013926040155958013381561125746764522793612928471666335475049131019410012687919615850936975866787106131622431810673548604773989655793028274754904167338414007720675887022281385792914298864315817950225246786298180238000509555209318333564110021099788431000728336780904573831984461939826194956695443649483379200328763556574132878359834296578109222548099215193183426116941057780675171219515417354212558068624339420206130130234720693890569239167962260565076381992010634139362335614318523022845159608525551720423776222585165381042256081165163598586083545575680298711945825989698
private theorem contains41 : oddKeep.all (fun q => (q==13) || decide (q∣elevenPool))=true := by decide +kernel
private theorem contains53 : broadKeep.all (fun q => (q==13) || decide (q∣elevenPool))=true := by decide +kernel
private theorem exponent_check : (List.range 800).all (fun k => (k==0) || (k==1) ||
    (elevenPool % (1+11^(2*k)) != 0))=true := by decide +kernel

theorem eleven_shift_squarefree {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (h13 : 13∣n) : Squarefree (1+11^n.factorization 11) := by
  have hm : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have ev := all_repeated_even D hm
  let e := n.factorization 11
  have sq : Squarefree (1+11^e) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp sm
    by_cases two : p=2
    · subst p
      have eq : e=2*(e/2) := by dsimp [e];omega
      have red : ((11:ZMod 4)^e)=1 := by rw [eq,pow_mul,show (11:ZMod 4)^2=1 by decide,one_pow]
      have rem := (ZMod.natCast_eq_natCast_iff' (11^e) 1 4).mp (by push_cast; exact red)
      change 4∣1+11^e at sm
      omega
    have hit := (dvd_mul_right p p).trans sm
    have ns := fun pm => repeated_misses_support D (Or.inl h13) hm pm hit
    have cop : Nat.Coprime (p*p) 2 := (hp.coprime_iff_not_dvd.mpr (fun h => two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun h => two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)))
    have nn := cop.dvd_of_dvd_mul_left (sm.trans (shift D (mem_of_repeated D hm)))
    exact ns ((D.repeated p).mpr ⟨hp,two,by simpa only [pow_two] using nn⟩)
  exact sq

theorem eleven_large_or_two {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    (largeSource n S 11).Nonempty ∨ n.factorization 11=2 := by
  by_cases has : (largeSource n S 11).Nonempty
  · exact Or.inl has
  apply Or.inr
  let e := n.factorization 11
  let X := 1+11^e
  have hm : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have mem := mem_of_repeated D hm
  have two : 2∣elevenPool := by decide +kernel
  have nz : elevenPool≠0 := by decide +kernel
  have sq := eleven_shift_squarefree D h13
  have parts : X.primeFactors⊆elevenPool.primeFactors := by
    intro q qm
    obtain ⟨qp,hit,_⟩ := Nat.mem_primeFactors.mp qm
    apply Nat.mem_primeFactors.mpr
    refine ⟨qp,?_,nz⟩
    by_cases q2 : q=2
    · simpa only [q2] using two
    have qn := to_n qp q2 (hit.trans (shift D mem))
    have ns := fun s => repeated_misses_support D (Or.inl h13) hm s hit
    have oq : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,ns⟩
    have hi : q≤131071 := by
      by_contra! large
      exact has ⟨q,mem_filter.mpr ⟨oq,large,hit⟩⟩
    have smallQ : q∈small (ordinary n S) 131071 := mem_filter.mpr ⟨oq,hi⟩
    have skip : q≠13 := by
      rintro rfl
      exact (by decide : (11:ℕ)≠103) (unique_parent_of_13 D (ten_forced D big h13).2.2.2.2.2.2.1 mem hit)
    rcases D.shape with s|s
    · have ok := List.all_eq_true.mp contains41 q (List.mem_toFinset.mp (odd_cover D (s.trans (by decide)) big h13 smallQ))
      simpa [skip] using ok
    · have ok := List.all_eq_true.mp contains53 q (List.mem_toFinset.mp (broad_cover D (s.trans (by decide)) big h13 smallQ))
      simpa [skip] using ok
  have div := (Nat.prod_primeFactors_dvd_iff nz).mpr parts
  rw [Nat.prod_primeFactors_of_squarefree sq] at div
  have top := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div
  have cut : elevenPool < 11^1600 := by decide +kernel
  have bound : e<1600 := by
    by_contra! h
    have lb := Nat.pow_le_pow_right (by decide : 0<11) h
    change 1+11^e≤elevenPool at top
    omega
  have ev := all_repeated_even D hm
  have ep := ((D.repeated 11).mp hm).1.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  change e%2=0 at ev
  change 0<e at ep
  have ok := List.all_eq_true.mp exponent_check (e/2) (List.mem_range.mpr (by omega))
  have eq : 2*(e/2)=e := by omega
  simp only [eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  have z : elevenPool%(1+11^e)=0 := Nat.mod_eq_zero_of_dvd div
  change e=2
  omega

end FiveNoFive
#print axioms FiveNoFive.eleven_shift_squarefree
#print axioms FiveNoFive.eleven_large_or_two
