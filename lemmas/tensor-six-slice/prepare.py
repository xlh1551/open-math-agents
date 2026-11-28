"""Reconstruct the four Lean data modules from the recorded points and minors."""
import json
from pathlib import Path

from packed_inverse import inverse
from verify_witnesses import verify
from generate_modules import write_table, write_certificates

root=Path(__file__).resolve().parent
for b in [6,7,20,21]:
    rec=json.loads((root/'witnesses'/f'tensor-witness-{b}.json').read_text())
    print(verify(rec),flush=True)
    W=[hex(row) for row in inverse(rec)]
    ns='TensorModularMinor.Seed'+str(b)
    lines=['import TensorPacked','namespace '+ns,'set_option maxRecDepth 12000']
    for name,col in zip(['x','y','z'],zip(*rec['factors'])):
        lines.append('def '+name+' : Array Nat := #['+', '.join(map(str,col))+']')
    lines.extend(['def W : Array Nat := #[\n'+',\n'.join(W)+']','end '+ns,''])
    (root/f'TensorData{b}.lean').write_text('\n'.join(lines))
    if b in (20,21):
        write_table(b,rec,W)
write_certificates()
with (root/'modules.txt').open('a') as manifest:
    manifest.write('TensorSixSeeds\n')
