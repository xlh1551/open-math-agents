"""Run the four independent arithmetic checks in proof order."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
for name in ("elderberry.py", "emilia.mjs", "eremurus.mjs", "erysimum.py"):
    print("Checking", name.split(".")[0], flush=True)
    cmd = ["node"] if name.endswith(".mjs") else [sys.executable, "-B"]
    subprocess.run(cmd + ["check_" + name], cwd=root, check=True)
