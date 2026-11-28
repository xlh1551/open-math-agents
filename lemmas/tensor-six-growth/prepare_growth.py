"""Extract the original width-two growth theorem with pinned source bytes and imports."""
import hashlib
from pathlib import Path
import sys
root=Path(__file__).resolve().parent
raw=Path(sys.argv[1]).read_bytes()
if hashlib.sha256(raw).hexdigest()!='fc23da12836e59c65801c53ecfcdbf4666a679c3b1f4dbc623b81b4f1583a285':
    sys.exit('The source does not match the pinned merged proof.')
source=raw.decode()
start=source.index('namespace CriticalTensor')
end=source.index('namespace CriticalTensor.ConsecutiveBorder.Binary')
(root/'TensorRectGrowth.lean').write_text('import TensorModularMinor\nimport Mathlib.Algebra.CharZero.Infinite\nimport Mathlib.LinearAlgebra.Matrix.Block\nimport Mathlib.Algebra.MvPolynomial.Funext\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.Ring\nimport Mathlib.LinearAlgebra.Matrix.ToLin\n\n/-! Rectangular growth and the width-two crossing theorem by @mattdorman, from merged project proof #13485. The growth argument below is reproduced with focused imports and classical decidability. https://github.com/lefttosolve2/open-math-agents/pull/13485 -/\n\nopen scoped Classical\nnoncomputable section\n\n' + source[start:end] + '\n#print axioms CriticalTensor.grow_rect\n#print axioms CriticalTensor.cross_width_two\n')
