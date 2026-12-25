"""Recomputes the stage bounds in main.tex from the accounting lemma (integers only). Not part of the proof.
usage: python3 -I check_tables.py 4    or    python3 -I check_tables.py 3"""
import sys
print("command: python3 -I", *sys.argv)
d=int(sys.argv[1]); INF=12   # degrees above 12 only add gain: weights are constant from 4 on
if d==4:
    a,avg=32,64; T1,T2,T3=[0,15,15,15,18],[0,9,12,15,18],[0,8,12,15,18]
    # (white bound p, blue bound q, kind played by Dominator, least white degree played, table)
    S=[(INF,INF,'W',5,T1),(4,INF,'W',4,T1),(3,INF,'B',5,T1),(3,4,'W',3,T2),(2,4,'B',4,T3),(2,3,'W',2,T3),(1,3,'B',3,T3),(1,2,'W',1,T3),(0,2,'B',2,T3)]
else:
    a,avg=7,13; A=[0,4,4,4,4]; C=[0,2,3,4,4]
    S=[(INF,INF,'W',4,A),(3,INF,'B',5,A),None,(2,4,'B',4,C),(2,3,'W',2,C),(1,3,'B',3,C),(1,2,'W',1,C),(0,2,'B',2,C)]   # stage 3 uses neighbour-dependent weights: by hand
prev=None
for k,s in enumerate(S,1):
    if s is None: print("stage",k,"is checked by hand in main.tex"); continue
    p,q,kind,lo,t=s; w=lambda j:t[min(j,4)]
    if prev: assert all(x>=y for x,y in zip(prev,t))
    prev=t
    delta=min(w(j)-w(j-1) for j in range(1,q+1)); assert delta>=0
    uW=lambda e:a-w(e-1)+delta*max(0,d-e)
    uB=lambda e:a-w(e)+delta*max(0,d-e-1)
    mW=min([uW(e) for e in range(1,p+1)],default=0); mB=min(uB(e) for e in range(0,p+1))
    white=lambda i:a+delta*max(0,d-i)+i*mW
    blue=lambda j:w(j)+j*mB
    Dom=min(white(i) for i in range(lo,p+1)) if kind=='W' else min(blue(j) for j in range(lo,q+1))
    Sta=min([white(i) for i in range(p+1)]+[blue(j) for j in range(1,q+1)])
    print(f"stage {k}: delta={delta} Dominator>={Dom} Staller>={Sta} round>={Dom+Sta} needed {2*avg}"); assert Dom+Sta>=2*avg and Dom>=avg
print("last stage: each move >=",a+d*t[1],"needed",avg); assert a+d*t[1]>=avg
