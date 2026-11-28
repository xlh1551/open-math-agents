from pathlib import Path
import os, subprocess, hashlib, json, tarfile
root = Path(__file__).resolve().parent
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join([str(root), env.get("LEAN_PATH", "")])
manifest = json.loads((root/"additional-sources.json").read_text())
with tarfile.open(root/"additional-certificates.tar.xz","r:xz") as archive:
    for name, digest in manifest.items():
        assert name.isidentifier()
        data = archive.extractfile(name+".lean").read()
        assert hashlib.sha256(data).hexdigest() == digest
        (root/(name+".lean")).write_bytes(data)
modules = list(manifest) + ['TensorGenericDefinition', 'TensorGenericDominance', 'TensorAxisPermutation', 'TensorRankBand', 'SevenGenericAssembly', 'SevenGenericRank', 'TensorGenericExistence', 'TensorGenericFamilies', 'TensorEightGenericSharpen', 'TensorGenericNineFirst']
for module in modules:
    subprocess.run(["lean", "-j1", "-o", module + ".olean", module + ".lean"], cwd=root, env=env, check=True)
