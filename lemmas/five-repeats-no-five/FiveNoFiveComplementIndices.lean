import FiveIndexPrimes104
import FiveNoFiveComplement
namespace FiveNoFive
open FiveIndexCertificate
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
theorem complementIndex31 : BadIndex 31 := by
  apply badIndex (q := 715827883) prime715827883 (by decide) (power_div (fuel := 5) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 178956971) prime715827883 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex37 : BadIndex 37 := by
  apply badIndex (q := 25781083) prime25781083 (by decide) (power_div (fuel := 6) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 6445271) prime25781083 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex43 : BadIndex 43 := by
  apply badIndex (q := 2932031007403) prime2932031007403 (by decide) (power_div (fuel := 6) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 733007751851) prime2932031007403 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex61 : BadIndex 61 := by
  apply badIndex (q := 768614336404564651) prime768614336404564651 (by decide) (power_div (fuel := 6) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 192153584101141163) prime768614336404564651 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex67 : BadIndex 67 := by
  apply badIndex (q := 7327657) prime7327657 (by decide) (power_div (fuel := 7) (by decide) (by decide) (by decide +kernel))
  apply block_step prime7327657 (by decide) (by decide) prime281833 (by decide) (by decide +kernel)
  apply block_complement (u := 3437) prime281833 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex79 : BadIndex 79 := by
  apply badIndex (q := 201487636602438195784363) prime201487636602438195784363 (by decide) (power_div (fuel := 7) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 50371909150609548946091) prime201487636602438195784363 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex109 : BadIndex 109 := by
  apply badIndex (q := 104124649) prime104124649 (by decide) (power_div (fuel := 7) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 5) prime104124649 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex127 : BadIndex 127 := by
  apply badIndex (q := 56713727820156410577229101238628035243) prime56713727820156410577229101238628035243 (by decide) (power_div (fuel := 7) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 251) prime56713727820156410577229101238628035243 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex139 : BadIndex 139 := by
  apply badIndex (q := 4506937) prime4506937 (by decide) (power_div (fuel := 8) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 132557) prime4506937 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex199 : BadIndex 199 := by
  apply badIndex (q := 267823007376498379256993682056860433753700498963798805883563) prime267823007376498379256993682056860433753700498963798805883563 (by decide) (power_div (fuel := 8) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 66955751844124594814248420514215108438425124740949701470891) prime267823007376498379256993682056860433753700498963798805883563 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex277 : BadIndex 277 := by
  apply badIndex (q := 25792643401363) prime25792643401363 (by decide) (power_div (fuel := 9) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 6448160850341) prime25792643401363 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex313 : BadIndex 313 := by
  apply badIndex (q := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) prime5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by decide) (power_div (fuel := 9) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 1390616559844342501559258923287468824611135756742612480434271880092590967305104524754532608683) prime5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex433 : BadIndex 433 := by
  apply badIndex (q := 2837017) prime2837017 (by decide) (power_div (fuel := 9) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 71) prime2837017 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex547 : BadIndex 547 := by
  apply badIndex (q := 1533926272849) prime1533926272849 (by decide) (power_div (fuel := 10) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 5) prime1533926272849 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex619 : BadIndex 619 := by
  apply badIndex (q := 1257388159910804265763446600825278256318012249697661907431303034629811311740864601663325811) prime1257388159910804265763446600825278256318012249697661907431303034629811311740864601663325811 (by decide) (power_div (fuel := 10) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 314347039977701066440861650206319564079503062424415476857825758657452827935216150415831453) prime1257388159910804265763446600825278256318012249697661907431303034629811311740864601663325811 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex739 : BadIndex 739 := by
  apply badIndex (q := 33407751111787921302306812882603339179) prime33407751111787921302306812882603339179 (by decide) (power_div (fuel := 10) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 8351937777946980325576703220650834795) prime33407751111787921302306812882603339179 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex1117 : BadIndex 1117 := by
  apply badIndex (q := 70533063399945787) prime70533063399945787 (by decide) (power_div (fuel := 11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 17633265849986447) prime70533063399945787 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex1123 : BadIndex 1123 := by
  apply badIndex (q := 26664334916566271989490176818526188623612993733773073764132624439822811) prime26664334916566271989490176818526188623612993733773073764132624439822811 (by decide) (power_div (fuel := 11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 6666083729141567997372544204631547155903248433443268441033156109955703) prime26664334916566271989490176818526188623612993733773073764132624439822811 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex1321 : BadIndex 1321 := by
  apply badIndex (q := 102725010187) prime102725010187 (by decide) (power_div (fuel := 11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 25681252547) prime102725010187 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex1453 : BadIndex 1453 := by
  apply badIndex (q := 52447489) prime52447489 (by decide) (power_div (fuel := 11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 5) prime52447489 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem complementIndex1471 : BadIndex 1471 := by
  apply badIndex (q := 87238974742151728369) prime87238974742151728369 (by decide) (power_div (fuel := 11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 5) prime87238974742151728369 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
def complementIndices : List ℕ := [31,37,43,61,67,79,109,127,139,199,277,313,433,547,619,739,1117,1123,1321,1453,1471]
theorem excluded_complement_indices : ∀ d ∈ complementIndices, BadIndex d := by
  intro d hd
  simp only [complementIndices,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact complementIndex31
  · exact complementIndex37
  · exact complementIndex43
  · exact complementIndex61
  · exact complementIndex67
  · exact complementIndex79
  · exact complementIndex109
  · exact complementIndex127
  · exact complementIndex139
  · exact complementIndex199
  · exact complementIndex277
  · exact complementIndex313
  · exact complementIndex433
  · exact complementIndex547
  · exact complementIndex619
  · exact complementIndex739
  · exact complementIndex1117
  · exact complementIndex1123
  · exact complementIndex1321
  · exact complementIndex1453
  · exact complementIndex1471
end FiveNoFive
#print axioms FiveNoFive.excluded_complement_indices
