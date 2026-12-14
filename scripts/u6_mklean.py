import os
import sympy as sp
from u6_gen import forms, lean
a,c,e,g,m=sp.symbols('a c e g m')
def rl(expr):  # sympy expr in a,c -> lean real string
    s=sp.sstr(sp.expand(expr)).replace('**','^')
    return s
def mk(par):
    P='O' if par=='odd' else 'E'
    out,wit,cs,asub,Den,Q,NT0,NT1=forms(par)
    if par=='odd':
        NBv=a**3*(2*a + c)**2*(c + 1)*(a + c - 1); NA0=2*a**4*(2*a + c)*(c + 1)*(a + c - 1); NA1=2*a**3*(c + 1)*(a + c - 1)*(4*a**2 + 2*a*c - c)
        sS='1'; sh='((c - 1) / 2)'; r='4 * a ^ 3 * (c + 1) * (a + c - 1) * Q%s a c / ((2 * c - 1) * Den%s a c)'%(P,P); s=1; rden='(2 * c - 1)'
        cn='2 * g + 1'; an='4 * g + 3 + e'
    else:
        NBv=a**3*(a + c)**2*(c + 2)*(2*a + c - 2); NA0=a**4*(a + c)*(c + 2)*(2*a + c - 2); NA1=a**3*(c + 2)*(2*a + c - 2)*(2*a**2 + 2*a*c - c)
        sS='2'; sh='((c - 2) / 2)'; r='a ^ 3 * (c + 2) * (2 * a + c - 2) * Q%s a c / ((c - 1) * Den%s a c)'%(P,P); s=2; rden='(c - 1)'
        cn='2 * g + 2'; an='4 * g + 5 + e'
    L=[]
    w=L.append
    w('/-\n  AxayCZ.U6%s — the six-threshold colouring at the exact thresholds, %s `c`.\n-/'%('Odd' if par=='odd' else 'Even', par))
    w('import AxayCZ.U6Gen\n\nopen Finset Asym\n\nnoncomputable section\n\nnamespace AxayU6\n')
    for nm,ex in [('Den',Den),('Q',Q),('NB',NBv),('NA0',NA0),('NA1',NA1),('NT0',NT0),('NT1',NT1)]:
        w('def %s%s (a c : ℝ) : ℝ := %s\n'%(nm,P,rl(ex)))
    for k,p in out.items():
        w('def %s%sn (e g : ℕ) : ℕ := %s\n'%(k,P,lean(p)))
    # casts
    for k,ex in [('Den','Den%s'%P),('NB','NB%s'%P),('NA0','NA0%s'%P),('NA1','NA1%s'%P)]:
        w('lemma %s%sn_cast (e g : ℕ) : ((%s%sn e g : ℕ) : ℝ) = %s (%s : ℕ) (%s : ℕ) := by\n  unfold %s%sn %s; push_cast; ring\n'%(k,P,k,P,ex,an,cn,k,P,ex))
    for k,T in [('LT1','NT1'),('LT0','NT0')]:
        w('lemma %s%sn_cast (e g : ℕ) : ((%s%sn e g : ℕ) : ℝ) = ((%s : ℕ) : ℝ) * Den%s (%s : ℕ) (%s : ℕ) - ((%s : ℕ) : ℝ) * %s%s (%s : ℕ) (%s : ℕ) := by\n  unfold %s%sn Den%s %s%s; push_cast; ring\n'%(k,P,k,P,an,P,an,cn,cn,T,P,an,cn,k,P,P,T,P))
    # facts
    lo_hi={'F1':('1','LTX'),}
    facts={'F1':('1','@A * DenP'),'F2':('2 * @C * NBP','@A * DenP'),'F3':('@C * NBP + @C * NA0P','@A * DenP'),
      'F4':('2 * @C * NA0P','@A * DenP'),'F5':('@C * NA0P','LT0P'),'F6':('@C * NA1P','LT1P'),'F7':('LT1P','LT0P'),
      'F8':('LT0P','@A * DenP'),'F9':('1','LT1P'),'F10':('@A * DenP + 1','@C * NA0P + LT0P'),
      'F11':('@A * DenP + 1','LT1P + LT0P'),'F12':('@C * (@C * NA1P)','@A * (@C * NA0P)'),'F13':('@C * LT0P','@A * LT1P')}
    def sub(st):
        for k in ['Den','NB','NA0','NA1','LT1','LT0']:
            st=st.replace(k+'P','%s%sn e g'%(k,P))
        return st.replace('@A','(%s)'%an).replace('@C','(%s)'%cn)
    for k,(lo,hi) in facts.items():
        w('lemma %s%s (e g : ℕ) : %s ≤ %s := by\n  have h : %s = %s + (%s) := by\n    simp only [%s]; ring\n  rw [h]; exact Nat.le_add_right _ _\n'%(
          k,P,sub(lo),sub(hi),sub(hi),sub(lo),lean(wit[k]),', '.join('%s%sn'%(x,P) for x in ['Den','NB','NA0','NA1','LT1','LT0'])))
    # real MQ
    w('''def MQr%s (a c D kB kA0 kA1 kT1 kT0 sS sP sM : ℝ) : ℝ :=
  sS * ((a - 1) ^ 2 * (D - 2 * kB) ^ 2 / 2 + (a - 1) * (D - kB - kA0) ^ 2 + (D - 2 * kA0) ^ 2 / 2)
    + (sP + sM) * a * ((D - kA1) ^ 2 - (D - kT1) ^ 2) / 2
    + sS / c * ((c - 2 * (sM * a) / a) * ((c * kA0) ^ 2 - 0 ^ 2) / 2 + 2 * 0 * (c * kA0 - 0))
    + sP / c * ((c - 2 * (sM * a) / a) * ((c * kA1) ^ 2 - 0 ^ 2) / 2 + 2 * 0 * (c * kA1 - 0))
    + sP / c * ((c - 2 * (sS * a + sP + sM * a) / a) * ((c * kT0) ^ 2 - (c * kT1) ^ 2) / 2
        + 2 * (sS * (a - 1) * kB + sS * kA0 + sP * kA1) * (c * kT0 - c * kT1))
    + ((c - 2 * (sS * a + sP + sM * a) / a) * ((a * kT1) ^ 2 - (c * kT0) ^ 2) / 2
        + 2 * (sS * (a - 1) * kB + sS * kA0 + sP * kA1) * (a * kT1 - c * kT0))
    + ((c - 2 * ((sS + sM) * a) / a) * ((a * kT0) ^ 2 - (a * kT1) ^ 2) / 2
        + 2 * (sS * (a - 1) * kB + sS * kA0 - sP * (kT1 - kA1)) * (a * kT0 - a * kT1))
    + ((c - 2 * ((sS + sM) * (a - 1)) / a) * ((a * D) ^ 2 - (a * kT0) ^ 2) / 2
        + 2 * (sS * (a - 1) * kB - sS * (kT0 - kA0) - sP * (kT1 - kA1) - sM * kT0) * (a * D - a * kT0))
'''%P)
    w('''set_option maxHeartbeats 4000000 in
lemma MQ_id%s (a c m : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (hD : Den%s a c ≠ 0) (h2 : %s ≠ 0) :
    MQr%s a c (a * Den%s a c * m) (c * m * NB%s a c) (c * m * NA0%s a c) (c * m * NA1%s a c)
        (m * (a * Den%s a c - c * NT1%s a c)) (m * (a * Den%s a c - c * NT0%s a c)) %s %s %s
      = (%s * (2 * c - %s) * c ^ 3) * (a * a * (a * Den%s a c * m)) ^ 2 / (8 * a ^ 6)
          * (%s) := by
  unfold MQr%s
  field_simp
  unfold Den%s Q%s NB%s NA0%s NA1%s NT0%s NT1%s
  ring
'''%(P,P,rden,P,P,P,P,P,P,P,P,P,sS,sh,sh,s,s,P,r,P,P,P,P,P,P,P,P))
    w('end AxayU6\n')
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','AxayCZ','U6%s.lean')%('Odd' if par=='odd' else 'Even'),'w').write('\n'.join(L))
mk('odd'); mk('even')
