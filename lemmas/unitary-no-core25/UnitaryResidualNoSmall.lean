import UnitaryResidualRange0
import UnitaryResidualRange8
import UnitaryResidualRange16
import UnitaryResidualRange24
import UnitaryResidualRange32
import UnitaryResidualRange40
import UnitaryResidualRange48
import UnitaryResidualRange56
namespace UnitaryResidual
theorem no_small {m : ℕ} {P : Finset ℕ} (C : Balance m P) (hm : m≤63) : False := by
  interval_cases m
  · exact reject0 C
  · exact reject1 C
  · exact reject2 C
  · exact reject3 C
  · exact reject4 C
  · exact reject5 C
  · exact reject6 C
  · exact reject7 C
  · exact reject8 C
  · exact reject9 C
  · exact reject10 C
  · exact reject11 C
  · exact reject12 C
  · exact reject13 C
  · exact reject14 C
  · exact reject15 C
  · exact reject16 C
  · exact reject17 C
  · exact reject18 C
  · exact reject19 C
  · exact reject20 C
  · exact reject21 C
  · exact reject22 C
  · exact reject23 C
  · exact reject24 C
  · exact reject25 C
  · exact reject26 C
  · exact reject27 C
  · exact reject28 C
  · exact reject29 C
  · exact reject30 C
  · exact reject31 C
  · exact reject32 C
  · exact reject33 C
  · exact reject34 C
  · exact reject35 C
  · exact reject36 C
  · exact reject37 C
  · exact reject38 C
  · exact reject39 C
  · exact reject40 C
  · exact reject41 C
  · exact reject42 C
  · exact reject43 C
  · exact reject44 C
  · exact reject45 C
  · exact reject46 C
  · exact reject47 C
  · exact reject48 C
  · exact reject49 C
  · exact reject50 C
  · exact reject51 C
  · exact reject52 C
  · exact reject53 C
  · exact reject54 C
  · exact reject55 C
  · exact reject56 C
  · exact reject57 C
  · exact reject58 C
  · exact reject59 C
  · exact reject60 C
  · exact reject61 C
  · exact reject62 C
  · exact reject63 C
#print axioms no_small
end UnitaryResidual
