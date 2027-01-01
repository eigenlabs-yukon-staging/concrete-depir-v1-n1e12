import sys,json,itertools,math
from functools import lru_cache

def shape(N,e):
    b=1<<e
    K=(N+b**3-1)//b**3
    h=3
    while math.comb(h,3)<K:h+=1
    T=[(i,j,k) for k in range(h) for j in range(k) for i in range(j)][:K]
    T[-1],T[0]=T[0],T[-1]
    assert {j for triple in T[:-1] for j in triple}==set(range(h))
    return h,b,K,T

def gate(t,a,b,M):
    return (((~a&~b) if t&1 else 0)|((~a&b) if t&2 else 0)|
            ((a&~b) if t&4 else 0)|((a&b) if t&8 else 0))&M

def columns(K):
    return [sum(((i>>j)&1)<<i for i in range(K)) for j in range((K-1).bit_length())]

def truth(inputs,G,M):
    V=list(inputs)
    for t,a,b in G:V.append(gate(t,V[a],V[b],M))
    return V

def rank_target(T,h):
    return [sum((j in tri)<<r for r,tri in enumerate(T)) for j in range(h)]

def verify_rank(T,h,G,O):
    K=len(T)
    V=truth(columns(K),G,(1<<K)-1)
    assert [V[o] for o in O]==rank_target(T,h)
    live=set(O)
    d=(K-1).bit_length()
    for i in reversed(range(len(G))):
        assert i+d in live
        live.update(G[i][1:])
    return len(G)

def mod(a,p):
    while a.bit_length()>=p.bit_length():a^=p<<(a.bit_length()-p.bit_length())
    return a

@lru_cache(None)
def field(e):
    for p in range((1<<e)+1,2<<e,2):
        if all(mod(p,d) for d in range(3,1<<(1+e//2),2)):return p
    raise AssertionError

def letter_masks(h,e):
    # F(0), nucleus, F(infinity), F(1), F(X), ...
    assert h<=e+3
    p=field(e)
    yield from ([1<<(j*e+i) for i in range(e)] for j in range(3))
    for s in range(h-3):
        rows=[1<<i for i in range(e)]
        for k in (1,2):
            for t in range(e):
                word=mod(1<<(s*k+t),p)
                for i in range(e):
                    if word>>i&1:rows[i]|=1<<(k*e+t)
        yield rows

def letters(h,e):
    seen={}
    G=[];out=[]
    for rows in letter_masks(h,e):
        W=[]
        for row in rows:
            a=row&-row
            u=a.bit_length()-1
            key=a
            while row!=key:
                v=row^key
                low=v&-v
                key|=low
                if key not in seen:
                    seen[key]=3*e+len(G)
                    G.append((6,u,low.bit_length()-1))
                u=seen[key]
            W.append(u)
        out.append(W)
    return G,out

def dec(e):
    if e==1:return 0
    return (1<<e)+dec(e//2)+dec(e-e//2)

def overhead(e):
    a=e//2
    return dec(a)+dec(e-a)+(1<<a)

def pairs(tri):
    a,b,c=tri
    def color(u):return (u//2)%2 if u<4 else u%2
    if color(a)==color(b):return a,b,c
    if color(a)==color(c):return a,c,b
    return b,c,a

def npairs(N,T,b):
    P={pairs(t)[:2] for t in T[:-1]}
    assert (0,1) in P
    return len(P)*b*b

def rank_scan(T,h,G,O):
    K=len(T);M=(1<<K)-1
    d=(K-1).bit_length()
    verify_rank(T,h,G,O)
    V=truth(columns(K),G,M)
    fan=[[] for _ in V]
    for i,(_,a,b) in enumerate(G,d):
        assert 0<=a<i and 0<=b<i
        fan[a].append(i);fan[b].append(i)
    for i in range(d,len(V)):
        reach={i};q=[i]
        for u in q:
            for v in fan[u]:
                if v not in reach:reach.add(v);q.append(v)
        W=V.copy();W[i]^=M
        for u in sorted(q[1:]):
            t,a,b=G[u-d];W[u]=gate(t,W[a],W[b],M)
        obs=0
        for o in O:obs|=V[o]^W[o]
        assert 0<(obs&V[i])<obs
        for j,x in enumerate(V):
            if j not in reach:
                assert 0<((x^V[i])&obs)<obs
    return len(G)

def point(k,e,R):
    N=10**k
    h,b,K,T=shape(N,e);m=h*b
    assert e>=2 and K>=4
    U=verify_rank(T,h,*R)
    A=len(letters(h,e)[0])
    P=npairs(N,T,b)
    GA=4*(N+P)-2
    GQ=U+A+h*overhead(e)+2*m-1
    GR=3*m-1
    blocks=(N+32767)//32768
    side=list(map(str,(N,blocks,blocks,N,GA,0,m-1,m)))
    name='conic-'+str(k)+'-'+str(e)
    p=dict(id=name,n0=str(N),s1=side,s2=side,gq=str(GQ),gr=str(GR),kc='p',kp='p')
    scores=dict(W=blocks*32768+GA,S=N,C=2*m-1,L=GQ+GR,P=N)
    return p,{key:str(val) for key,val in scores.items()}

class Net:
    def __init__(self,n):
        self.n=n
        self.g=[]
    def put(self,t,a,b):
        self.g.append((t,a,b));return self.n+len(self.g)-1
    def copy(self,ins,G,O):
        wires=list(ins)
        for t,a,b in G:wires.append(self.put(t,wires[a],wires[b]))
        return [wires[o] for o in O]
    def parity(self,W,neg=False):
        assert len(W)>=2 or not neg
        z=W[0]
        for j,u in enumerate(W[1:]):z=self.put(9 if j==0 and neg else 6,z,u)
        return z
    def run(self,X,O,M):
        assert len(X)==self.n
        V=truth(X,self.g,M)
        return [V[o] for o in O]

def both(C,a,b):
    u,s=a;v,t=b
    return C.put(1<<(s*2+t),u,v),1

def decode(C,W):
    if len(W)==1:return [(W[0],0),(W[0],1)]
    i=len(W)//2
    lo=decode(C,W[:i]);hi=decode(C,W[i:])
    return [both(C,u,v) for v in hi for u in lo]

def group(C,W,f):
    i=len(W)//2
    lo=[both(C,u,(f,1)) for u in decode(C,W[:i])]
    hi=decode(C,W[i:])
    return [both(C,u,v)[0] for v in hi for u in lo]

def query(N,e,R):
    h,b,K,T=shape(N,e);m=h*b
    w=(N-1).bit_length()
    C=Net(w+m-1)
    F=C.copy(range(3*e,w),*R)
    G,O=letters(h,e)
    A=C.copy(range(3*e),G,list(itertools.chain(*O)))
    E=[]
    for j in range(h):E.extend(group(C,A[j*e:(j+1)*e],F[j]))
    Q=[C.put(6,w+j-1,E[j]) for j in range(1,m)]
    assert len(C.g)==len(R[0])+len(G)+h*overhead(e)+2*m-1
    return C,E,Q

def support(i,e,T):
    b=1<<e;p=field(e)
    x,y,z=((i>>(e*k))%(1<<e) for k in range(3))
    def val(j):
        if j<3:return (x,y,z)[j]
        s=j-3
        return mod(x^(y<<s)^(z<<(2*s)),p)
    return tuple(j*b+val(j) for j in T[i//b**3])

def answer(N,e,side):
    h,b,K,T=shape(N,e);m=h*b
    # First N inputs are literal live data wires obtained from consecutive block reads.
    C=Net(N+m-1)
    Q=list(range(N,N+m-1))
    Y=[C.parity(Q,side==1)]+Q
    sums=[[] for _ in Y];D={}
    for i in range(N):
        u,v,w=support(i,e,T)
        a,c,d=pairs((u//b,v//b,w//b))
        loc={j//b:j for j in (u,v,w)}
        pair=(loc[a],loc[c]);l=loc[d]
        if pair not in D:D[pair]=(C.put(8,Y[pair[0]],Y[pair[1]]),[])
        prod,L=D[pair]
        sums[l].append(C.put(8,i,prod))
        L.append(C.put(8,i,Y[l]))
    assert len(D)==npairs(N,T,b)
    for (u,v),(_,L) in D.items():
        d=C.parity(L)
        sums[u].append(C.put(8,d,Y[v]))
        sums[v].append(C.put(8,d,Y[u]))
    O=[C.parity(L) for L in sums]
    assert len(C.g)==4*(N+len(D))-2
    return C,O

def recon(m):
    C=Net(3*m)
    out=C.parity([C.put(8,j,C.put(6,m+j,2*m+j)) for j in range(m)])
    assert len(C.g)==3*m-1
    return C,[out]

def allbits(w):
    M=(1<<(1<<w))-1
    return M,[M//((1<<(1<<j))+1)<<(1<<j) for j in range(w)]

def tiny():
    # Rank words 00,01,10,11 omit groups 0,2,1,3 respectively.
    return 201,2,([(14,0,1),(13,0,1),(11,0,1),(7,0,1)],[2,3,4,5])

def small_case_test():
    N,e,R=tiny()
    h,b,K,T=shape(N,e);m=h*b
    rank_scan(T,h,*R)
    C,E,Q=query(N,e,R)
    A,U=answer(N,e,0);B,V=answer(N,e,1)
    H,J=recon(m)
    M,Z=allbits(m-1)
    # One column per mask, batch all valid indices.
    w=(N-1).bit_length()
    for i in range(N):
        x=[M if i>>j&1 else 0 for j in range(w)]
        y=C.run(x+Z,E+Q,M)
        S=support(i,e,T)
        expected=[M if j in S else 0 for j in range(m)]
        assert y[:m]==expected and y[m:]==[u^v for u,v in zip(Z,expected[1:])]
        D=[M if (j*j+j*19+3)%13<6 else 0 for j in range(N)]
        a=A.run(D+Z,U,M)
        b2=B.run(D+y[m:],V,M)
        assert H.run(y[:m]+a+b2,J,M)==[D[i]]
    # All basis records x all masks, each server separately.
    for C0,W,side in [(A,U,0),(B,V,1)]:
        P=M if side else 0
        for z in Z:P^=z
        q=[P]+Z
        for i in range(N):
            D=[0]*N;D[i]=M
            a=C0.run(D+Z,W,M)
            want=[0]*m
            u,v,w=support(i,e,T)
            want[u],want[v],want[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            assert a==want
    # Exhaust the reconstruction circuit on the attainable differences
    # by testing each possible target against each basis record.
    for i in range(N):
        E0=[M if j in support(i,e,T) else 0 for j in range(m)]
        r=[x^y for x,y in zip(q,E0)]
        for j in range(N):
            u,v,w=support(j,e,T)
            a=[0]*m;c=[0]*m
            a[u],a[v],a[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            c[u],c[v],c[w]=r[v]&r[w],r[u]&r[w],r[u]&r[v]
            assert H.run(E0+a+c,J,M)==[M if i==j else 0]
    # Recursive decoders and polynomial reduction for nontrivial field points.
    for width in (4,5,8):
        D=Net(width+1);O=group(D,list(range(width)),width)
        M0,X=allbits(width+1)
        assert D.run(X,O,M0)==[1<<((1<<width)+i) for i in range(1<<width)]
        assert len(D.g)==overhead(width)+(1<<width)
    h,e=6,3
    G,O=letters(h,e)
    X=columns(1<<(3*e))
    Y=truth(X,G,(1<<(1<<(3*e)))-1)
    for i in range(1<<(3*e)):
        for j in range(h):
            val=sum(((Y[u]>>i)&1)<<k for k,u in enumerate(O[j]))
            assert val==support(i,e,[(j,j,j)])[0]%(1<<e)
    count=0
    for k,(exp,R) in RANKS.items():
        real_h,_,_,triples=shape(10**k,exp)
        count+=rank_scan(triples,real_h,*R)
        point(k,exp,R)
    return dict(passed=True,indices=N,masks=1<<(m-1),basis_records=N,rank_gates=count)

def native_points():
    out=[]
    for k,(e,R) in RANKS.items():
        p,s=point(k,e,R)
        side=dict(zip('S R B U GA GP Cq Ca'.split(),map(int,p['s1'])))
        out.append(dict(n0=10**k,params=dict(k=k,e=e),servers=[side,side.copy()],
                        GQ=int(p['gq']),GR=int(p['gr']),kc='perfect',kp='perfect'))
    return out

def nominations():return []

def main():
    arg=json.load(sys.stdin)
    assert arg['k'] in RANKS
    if arg['mode']=='small_case_test':
        print(json.dumps(small_case_test()))
    else:
        assert arg['mode']=='size'
        pts=native_points()
        print(json.dumps([dict(point=p,scores=point(k,e,R)[1])
                          for p,(k,(e,R)) in zip(pts,RANKS.items())]))

RANKS={
12:[11,[[[1,1,2],[8,0,7],[1,3,4],[1,5,6],[8,9,10],[8,8,11],[4,1,2],[2,0,13],[8,14,11],[14,12,15],[2,1,2],[2,0,17],[8,18,11],[8,0,17],[8,20,11],[14,19,21],[14,16,22],[8,1,2],[8,0,24],[8,25,11],[4,3,4],[8,27,10],[8,14,28],[14,26,29],[8,0,13],[8,31,28],[8,20,28],[2,0,7],[2,3,4],[8,35,10],[8,34,36],[14,33,37],[14,32,38],[14,30,39],[14,23,40],[8,18,36],[8,20,36],[14,42,43],[8,25,36],[8,3,4],[8,46,10],[8,14,47],[14,45,48],[14,44,49],[2,0,24],[8,51,47],[4,5,6],[8,9,53],[8,31,54],[14,52,55],[8,18,54],[8,51,54],[8,27,53],[8,8,59],[14,58,60],[14,57,61],[14,56,62],[14,50,63],[14,41,64],[8,20,59],[8,35,53],[8,14,67],[14,66,68],[8,46,53],[8,34,70],[8,8,70],[14,71,72],[14,69,73],[8,31,70],[8,51,70],[14,75,76],[2,5,6],[8,9,78],[8,14,79],[8,25,79],[8,27,78],[8,20,82],[14,81,83],[14,80,84],[14,77,85],[14,74,86],[8,35,78],[8,18,88],[8,20,88],[14,89,90],[8,25,88],[8,46,78],[8,14,93],[14,92,94],[14,91,95],[8,51,93],[8,5,6],[8,9,98],[8,31,99],[14,97,100],[8,27,98],[8,8,102],[8,35,98],[8,34,104],[8,18,104],[14,105,106],[14,103,107],[14,101,108],[14,96,109],[14,87,110],[14,65,111],[8,31,11],[14,12,113],[8,51,11],[14,19,115],[14,114,116],[8,34,28],[14,118,29],[8,18,28],[8,51,28],[8,8,36],[14,121,122],[14,120,123],[14,119,124],[14,117,125],[8,51,36],[14,42,127],[8,34,47],[8,31,47],[14,129,130],[14,128,131],[8,25,47],[14,133,55],[8,20,54],[8,25,54],[8,14,59],[14,136,137],[14,135,138],[14,134,139],[14,132,140],[14,126,141],[8,51,59],[8,31,67],[14,143,144],[8,14,70],[14,71,146],[14,145,147],[8,18,70],[8,25,70],[14,149,150],[8,31,79],[8,34,82],[8,51,82],[14,153,154],[14,152,155],[14,151,156],[14,148,157],[8,51,88],[14,89,159],[8,34,93],[8,31,93],[14,161,162],[14,160,163],[8,25,93],[8,18,99],[14,165,166],[8,14,102],[8,8,104],[14,169,106],[14,168,170],[14,167,171],[14,164,172],[14,158,173],[14,142,174],[14,15,113],[14,21,115],[14,176,177],[8,8,28],[14,179,32],[8,25,28],[8,14,36],[14,181,182],[14,120,183],[14,180,184],[14,178,185],[14,43,127],[8,8,47],[8,18,47],[14,188,189],[14,187,190],[8,34,54],[14,192,57],[8,34,59],[8,31,59],[14,194,195],[14,135,196],[14,193,197],[14,191,198],[14,186,199],[8,25,59],[8,18,67],[14,201,202],[14,72,146],[14,203,204],[8,20,70],[8,34,79],[14,206,207],[8,18,79],[8,8,82],[8,25,82],[14,210,211],[14,209,212],[14,208,213],[14,205,214],[14,90,159],[8,8,93],[8,18,93],[14,217,218],[14,216,219],[8,34,99],[8,20,99],[14,221,222],[8,31,102],[8,14,104],[14,225,106],[14,224,226],[14,223,227],[14,220,228],[14,215,229],[14,200,230],[14,113,26],[14,16,232],[14,118,179],[14,121,181],[14,33,235],[14,234,236],[14,233,237],[8,31,36],[14,239,45],[14,129,188],[14,240,241],[8,20,47],[8,8,54],[14,243,244],[14,136,194],[14,58,246],[14,245,247],[14,242,248],[14,238,249],[8,18,59],[8,34,67],[14,251,252],[8,20,67],[14,254,75],[14,253,255],[14,149,206],[8,8,79],[8,20,79],[8,14,82],[14,259,260],[14,258,261],[14,257,262],[14,256,263],[8,34,88],[14,265,92],[14,161,217],[14,266,267],[8,20,93],[8,8,99],[14,269,270],[8,51,99],[8,18,102],[8,31,104],[14,273,274],[14,272,275],[14,271,276],[14,268,277],[14,264,278],[14,250,279],[8,34,11],[14,281,19],[14,282,177],[14,26,118],[14,37,122],[14,179,285],[14,284,286],[14,283,287],[14,182,239],[14,48,130],[14,289,290],[14,189,243],[8,14,54],[14,60,137],[14,293,294],[14,292,295],[14,291,296],[14,288,297],[14,195,251],[8,8,67],[8,51,67],[14,300,301],[14,299,302],[14,76,150],[8,51,79],[14,258,305],[14,207,306],[14,304,307],[14,303,308],[8,31,82],[8,8,88],[14,310,311],[14,94,162],[14,312,313],[14,218,269],[8,14,99],[8,25,99],[8,20,102],[14,317,318],[14,316,319],[14,315,320],[14,314,321],[14,309,322],[14,298,323],[14,29,32],[14,120,33],[14,325,326],[14,235,285],[14,327,328],[14,52,133],[14,289,330],[14,192,244],[14,66,143],[14,293,333],[14,332,334],[14,331,335],[14,329,336],[14,201,252],[8,25,67],[14,300,339],[14,338,340],[14,152,209],[14,259,305],[14,342,343],[14,80,344],[14,341,345],[8,18,82],[8,14,88],[14,347,348],[14,349,97],[14,165,221],[14,270,316],[14,351,352],[8,34,102],[8,51,102],[14,354,355],[14,353,356],[14,350,357],[14,346,358],[14,337,359],[14,127,45],[14,44,361],[14,362,47],[14,68,144],[14,293,364],[14,332,365],[14,363,366],[14,202,254],[14,301,339],[14,368,369],[14,81,153],[14,260,310],[14,210,372],[14,371,373],[14,370,374],[8,31,88],[14,347,376],[14,100,166],[14,377,378],[14,222,272],[8,25,102],[14,354,381],[14,317,382],[14,380,383],[14,379,384],[14,375,385],[14,367,386],[14,55,57],[14,135,58],[14,388,389],[14,390,136],[14,59,67],[14,391,392],[14,83,154],[14,211,265],[14,311,348],[14,395,396],[14,394,397],[14,103,168],[14,376,399],[14,224,273],[14,355,381],[14,318,402],[14,401,403],[14,400,404],[14,398,405],[14,393,406],[14,281,70],[14,408,79],[14,376,105],[14,225,274],[14,169,411],[14,410,412],[14,397,413],[14,82,414],[14,409,415],[14,281,89],[14,417,216],[14,92,93],[14,418,419],[14,99,102],[14,105,412],[14,421,422],[14,420,423]],[112,175,231,280,324,360,387,407,416,424]]]}

if __name__=="__main__":main()
