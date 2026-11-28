"""Prepare the pinned Star Fleet Math sources in this directory."""
import hashlib
import io
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import zipfile

root = Path(__file__).resolve().parent
archive = Path(sys.argv[1]).read_bytes()
expected = 'd8a875729f4f45838b1371844d7090276329492b8ad985d66cf739820960ce4a'
if hashlib.sha256(archive).hexdigest() != expected:
    sys.exit('The archive differs from the release used for the proof audit.')
with zipfile.ZipFile(io.BytesIO(archive)) as release:
    data = release.read('erdos1189_bbmst_lower_lean_source.tar.gz')
modules = (root / 'modules.txt').read_text().splitlines()
with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as sources:
    for module in modules:
        if not re.fullmatch(r'Research\.[A-Za-z0-9_]+', module):
            sys.exit('Unexpected module name')
        path = module.replace('.', '/') + '.lean'
        source = sources.extractfile(path).read().decode()
        (root / path).write_text(source.replace('Erdos1189', 'SFM1189'))
with (root / 'port.patch').open() as patch:
    subprocess.run(['patch', '--batch', '-p1'], stdin=patch, cwd=root, check=True)
