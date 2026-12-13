"""Check the period and preperiod of each public strict greedy sequence. No research code used."""
import argparse
from hashlib import sha256
import json
from pathlib import Path


def require(t,detail):
    if not t:
        raise ValueError(detail)


def rays(starts,step,limit):
    """All nonnegative translates up to (but excluding) limit, by doubling."""
    x=starts
    mask=(1<<limit)-1
    while step<limit:
        x|=(x<<step)&mask
        step*=2
    return x & mask


def verify(f,d,k,p):
    """The recorded k,p only propose the decomposition. No trust in the recorded period test."""
    require(f>=1 and d>=1 and k>=0 and p>0,'parameters')
    # With first seed f, forbid everything below g. Greedily take the least available bit.
    # At each step x is fresh, so X<<x contains precisely its sums with distinct older terms.
    g=f+d
    X=1<<f
    unavailable=(1<<g)-1
    seq=[f]
    while len(seq)<k+p:
        bit=(~unavailable)&(unavailable+1)
        x=bit.bit_length()-1
        seq.append(x)
        unavailable|=bit | (X<<x)
        X|=bit
    nxt=((~unavailable)&(unavailable+1)).bit_length()-1
    require((seq+[nxt])[:2]==[f,g],(f,d,'seeds'))
    R=seq[k:]
    period=nxt-R[0]
    require(period>0 and R[-1]<nxt,(f,d,'period'))
    # The first k terms form the finite prefix. The last p start arithmetic progressions.
    # The ordinary distinct sums of X are known above g. For every r in R and
    # a in X we may now add r+period to a, including when r=a. This exhausts
    # all sums using later terms, after allowing further increments of period.
    limit=2*R[-1]+2*period
    sums=unavailable & ~X
    more=0
    for r in R:
        more|=X<<r
    sums|=rays(more<<period,period,limit)
    Y=X & ~((1<<R[0])-1)
    members=X|rays(Y<<period,period,limit)
    mask=(1<<limit)-(1<<(g+1))
    require(((members^sums)&mask)==mask,(f,d,'greedy law'))
    # Beyond 2*R[-1]+period both predicates are periodic. Require a primitive
    # gap word and that it cannot start one gap earlier.
    gaps=[b-a for a,b in zip(R,R[1:]+[nxt])]
    require(all(gaps!=gaps[t:]+gaps[:t] for t in range(1,p) if p%t==0),(f,d,'nonminimal period'))
    require(not k or R[0]-seq[k-1]!=gaps[-1],(f,d,'nonminimal preperiod'))
    return period


def audit(data,progress=False):
    grid={}
    for line in data.decode().splitlines():
        f,d,k,p,_=map(int,line.split())
        require((f,d) not in grid,'duplicate')
        grid[f,d]=(k,p)
    require(set(grid)=={(f,d) for f in range(1,41) for d in range(1,501)},'grid')
    count=0
    digest=sha256()
    for (f,d),(k,p) in sorted(grid.items()):
        t=verify(f,d,k,p)
        digest.update(f'{f} {d} {k} {p} {t}\n'.encode('ascii'))
        count+=1
        if progress and count%500==0:
            print(count,flush=True)
    return {'certified':count,'records_sha256':digest.hexdigest()}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cache',type=Path)
    args=parser.parse_args()
    root=Path(__file__).resolve().parent
    data=(args.cache/'grid').read_bytes()
    require(sha256(data).hexdigest()==json.loads((root/'sources.json').read_bytes())['grid']['sha256'],'grid digest')
    result=audit(data,True)
    print(result)
    require(result=={'certified':20000,
            'records_sha256':'386825116788b6555cd0a099220e7a394b8cdab6e3d4184bafa55e820348e8dc'},
            'different list of certified periods')
