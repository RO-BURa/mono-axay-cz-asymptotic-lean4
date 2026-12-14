# Prepared with an AI Assistant.
# Counter-test for the bound without the free pair term: colour the J- class red on the J+ end
# window of the fixed family (c = 3) and split the exact change of the cost into the coloured
# part (omega in [0, 1]) and the free part (omega in (1, Lambda]).  The bound of
# ThetaPairK.cost_ge_odd_front_keep sees only the coloured part.
import os, sys
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
from fractions import Fraction as F
from pairfam_formula import family
src=open(os.path.join(here,'cont_step_exact.py')).read()
src=src.replace("    out+=free\n    return out/c","    return out/c, free/c")
ns={'__file__':os.path.join(here,'cont_step_exact.py')}; exec(compile(src,'cont_step_exact_split','exec'),ns)
for a0,c0 in [(61,3),(201,3)]:
    prm,r=family(a0,c0); cols=ns['family_cols'](a0,c0,prm)
    c0p,f0=ns['J'](a0,c0,cols)
    m2,q2=cols[2]; s1=cols[1][0][2][0]
    new=list(cols); new[2]=([(F(0),s1,0),(s1,m2[1][1],1)],q2)
    c1p,f1=ns['J'](a0,c0,new); T=c0p+f0
    print(a0,c0,'free part of the family / cost = %.4e'%float(f0/T))
    print(a0,c0,'J- red on the J+ end window: coloured part %+.3e, free part %+.3e, total %+.3e (relative)'%(
        float((c1p-c0p)/T),float((f1-f0)/T),float((c1p+f1-c0p-f0)/T)),flush=True)
