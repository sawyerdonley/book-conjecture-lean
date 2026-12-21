"""Verify pinned checkout commits and tracked source cleanliness."""
import json
from pathlib import Path
import subprocess

for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    name = package["name"]
    root = Path(".lake/packages") / name
    command = ["git", "-C", root]
    head = subprocess.check_output(command + ["rev-parse", "HEAD"], text=True).strip()
    assert head == package["rev"], (name, head, package["rev"])
    subprocess.run(command + ["diff", "--exit-code", "HEAD"], check=True)
    print(f"{name} {head}")
