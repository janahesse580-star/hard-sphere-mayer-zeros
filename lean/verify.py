"""Verify the supplementary insertion lemma, optionally using an existing LEAN_PATH."""
from pathlib import Path
import sys, subprocess, re
cwd=Path(__file__).resolve().parent
assert sys.flags.optimize==0
assert sys.argv[1:] in ([],['--direct'])
args=[] if sys.argv[1:] else ['lake','env']
def run(t):
    p=subprocess.run(t,cwd=cwd,encoding='utf8',stderr=subprocess.STDOUT,stdout=subprocess.PIPE)
    out=p.stdout.strip()
    print(out)
    assert p.returncode==0 and 'warning:' not in out and 'error:' not in out
    return out
version=run(['lean','--version'])
assert 'version 4.37.0,' in version
s=(cwd/'Insertion.lean').read_text(encoding='utf8')
assert re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b',s) is None
expected=set(re.findall(r'^#print axioms (\w+)$',s,re.M))
assert expected=={'log_insertion','log_bound','conditional_bound','transfer','bounds'}
out=run(args+['lean','-j','2','-M','3000','-T','800000','Insertion.lean'])
for name in sorted(expected):
    rows=re.findall(r"^'Insertion\."+name+r"' depends on axioms: \[(.*)\]$",out,re.M)
    assert len(rows)==1 and set(rows[0].split(', '))=={'propext','Classical.choice','Quot.sound'}
print('PASS five axiom reports. Scope limited to the finite insertion estimate.')
