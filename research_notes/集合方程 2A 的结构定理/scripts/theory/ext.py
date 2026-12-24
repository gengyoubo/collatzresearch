import sys
sys.stdout.reconfigure(encoding="utf-8")
from pypdf import PdfReader
r = PdfReader(sys.argv[1])
t = "\n".join((p.extract_text() or "") for p in r.pages)
import re
print(len(t))
for kw in ["mod", "divisible", "residue", "order of 2", "Theorem"]:
    for m in re.finditer(kw, t):
        s = t[max(0,m.start()-200):m.start()+250].replace("\n"," ")
        print("==", kw, ":", s); 
