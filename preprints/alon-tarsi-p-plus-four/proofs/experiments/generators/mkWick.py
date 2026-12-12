"""Construct a short certificate of the covariance evaluation.
The kernel recomputes every polynomial in these declarations.
"""
from mkcover import *
import wick

def decode(k):
    L=[]
    for p in primes:
        h=0
        while k%p==0:
            k//=p
            h+=1
        L.append(h)
    assert k==1
    d,x,y=L[0],L[1:8],L[8:]
    return d,tuple(x[1:]+x[:1]),tuple(y[1:]+y[:1])

def polynomial(terms):
    P=Counter()
    for k,z in terms:
        d,u,v=decode(k)
        for (h,s,r,a),y in wick.wick(u,v).items():
            P[2**d*3**s*5**r*7**h*11**(6-a)]+=y*z
    return sorted((k,z) for k,z in P.items() if z)

header="""
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace PlusFour.WickData
"""
def data(chunk=64):
    P=list(go((),()).items())
    return [P[i:i+chunk] for i in range(0,len(P),chunk)]

def generate(size=16):
    L=data()
    for base in range(0,len(L),size):
        name='WickBatch'+str(base//size)
        with (ROOT/(name+'.lean')).open('w') as f:
            f.write('import PlusFour.Combine\nimport PlusFour.DAG4\n\n/-! Generated arithmetic certificate for the odd contraction. -/\n'+header+'\nopen PlusFour.CoverData\n')
            for j,P in enumerate(L[base:base+size],base):
                defpoly(f,'coeffs'+str(j),polynomial(P))
                f.write(f'theorem check{j} : withCoeff ps0_{j} = some coeffs{j} := by decide +kernel\n\n')
            f.write('end PlusFour.WickData\n')
    with (ROOT/'WickGrid.lean').open('w') as f:
        for j in range((len(L)+size-1)//size):f.write(f'import PlusFour.WickBatch{j}\n')
        f.write('import PlusFour.Grid\n\n/-! All batches contribute to a single small numerator. -/\n'+header+'\nopen PlusFour.CoverData\n')
        f.write('def chunks : List Sparse := '+packlst('ps0_'+str(j) for j in range(len(L)))+'\n')
        f.write('def results : List Sparse := '+packlst('coeffs'+str(j) for j in range(len(L)))+'\n')
        f.write('theorem checks : chunks.map withCoeff = results.map some := by\n')
        f.write('  simp only [chunks,results,List.map_cons,List.map_nil,\n    '+','.join('check'+str(j) for j in range(len(L)))+']\n\n')
        P=polynomial(go((),()).items())
        defpoly(f,'small',P)
        f.write('theorem check_total : Sparse.total results = small := by decide +kernel\n\n')
        f.write('theorem contracted : combined grid = poly small * core := by\n')
        f.write('  rw [← check_total]\n  exact from_chunks chunks results checks\n\nend PlusFour.WickData\n')
        print('batch count',(len(L)+size-1)//size,'compressed terms',len(P))
if __name__=="__main__" and 'test' not in sys.argv: generate(*map(int,sys.argv[1:]))


def entries():
    N,_=wick.numerator()
    U=sorted(N,key=lambda ij: 2**ij[0]*15**ij[1])
    with (ROOT/'Numerator.lean').open('w') as f:
        f.write('import PlusFour.WickGrid\nimport PlusFour.Expand\n\n/-! Exact bivariate numerator, checked by expansion. -/\n')
        f.write('set_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 60000\nnamespace PlusFour\nopen WickData\n\n')
        f.write('def numerator : List Entry := [\n  ')
        for j,(a,b) in enumerate(U):
            if j:f.write(',\n  ' if j%4==0 else ',')
            f.write(f'⟨{a},{b},{N[a,b]}⟩')
        f.write(']\n\n')
        f.write("""theorem denominator_check : (small.map Hat.read).map Hat.asTerm = small := by
  decide +kernel

theorem numerator_check : Sparse.total ((small.map Hat.read).map Hat.expand) =
    numerator.map Entry.asTerm := by decide +kernel

theorem series_identity : combined grid = (numerator.map Entry.jet).sum * core := by
  have h := expand_ok (small.map Hat.read)
  rw [denominator_check,numerator_check,entries_ok] at h
  rw [contracted,h]

end PlusFour
""")
    print('entries',len(U))
if __name__=="__main__" and 'test' not in sys.argv:entries()

