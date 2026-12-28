"""Verify all Sanguinaria53 public theorem names and axiom reports."""
from pathlib import Path
import re
if not __debug__:
    raise SystemExit("Run with assertions enabled")
modules = Path("modules.txt").read_text().splitlines()
assert len(modules) == len(set(modules)) == 12
assert set(modules) == {p.stem for p in Path(".").glob("Sanguinaria53*.lean")}
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for m in modules:
    src = Path(m+".lean").read_text()
    log = Path(m+".audit.log").read_text()
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b",src)
    names = re.findall(r"^theorem (\w+)",src,re.M)
    assert names == re.findall(r"^#print axioms (\w+)",src,re.M)
    assert len(names) == len(log.splitlines()) > 0
    for name, line in zip(names,log.splitlines()):
        match = re.fullmatch(r"'FiveSeedForest\.(\w+)' depends on axioms: \[([^\]]*)\]",line)
        assert name not in seen
        if match:
            assert match[1] == name and set(match[2].split(", ")) <= allowed
        else:
            assert line == f"'FiveSeedForest.{name}' does not depend on any axioms"
        seen.add(name)
assert len(seen) == 497
print(len(modules), "modules and", len(seen), "theorem reports checked")
