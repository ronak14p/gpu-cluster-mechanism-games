"""Check every project source and query the kernel dependencies of all theorems."""
from pathlib import Path
import re
import subprocess

files = sorted(p for p in Path(".").rglob("*.lean") if ".lake" not in p.parts)
forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|opaque)\b|@\[\s*extern\b")
names = []
for path in files:
    src = path.read_text()
    assert not forbidden.search(src), path
    found = re.findall(r"^theorem\s+(\w+)", src, re.M)
    assert len(found) == len(re.findall(r"\btheorem\b", src)), path
    names.extend("GPU." + x for x in found)
assert 45 <= len(names) <= 65 and len(set(names)) == len(names)
query = "import GpuClusterGames\n" + "".join(f"#print axioms {n}\n" for n in names)
result = subprocess.run(["nice","-n","15","lake","env","lean","--stdin"],
                        input=query, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
Path("lean_check.log").write_text(result.stdout)
result.check_returncode()
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", result.stdout):
    seen.append(match[1])
    deps = {s.strip() for s in (match[2] or "").split(",") if s.strip()}
    assert deps <= allowed, (match[1], deps)
assert seen == names, set(names)-set(seen)
print(f"PASS: {len(names)} / {len(names)} theorems, {len(files)} Lean files, standard axioms only")
