"""Width seven. Independent finite checks from the distributed Lean source data."""
import ast, re, sys
from collections import deque
from functools import lru_cache
from itertools import combinations_with_replacement as bags, product
from pathlib import Path

ROOT=Path(sys.argv[1] if len(sys.argv)>1 else "width-seven")
def read(name):
    return (ROOT/(name+'.lean')).read_text(encoding='utf-8')

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

B=ast.literal_eval(read('Lower').split(':= #')[1].splitlines()[0])
require(len(B)==512 and set(B)<={0,1,2},'potential')
def val(p,m,l,r):
    extra=0 if l>=8 else -1 if r>=8 else B[256*p+64*m+8*l+r]
    return r//2-l//2+extra

@lru_cache(None)
def graph(p,n,helpers):
    points={}
    for j in range(n):
        c=p+j
        for r,s in enumerate([7,5,3,1] if c%2 else [2,4,6]):
            points[4*j+r]=((s+c)//2,(s-c)//2)
    adj={v:[] for v in range(4*n+2)}
    for v,(a,b) in points.items():
        for u,(x,y) in points.items():
            if abs(a-x)+abs(b-y)==1:
                adj[v].append(u)
        if helpers:
            for side,end in enumerate([0,n-1]):
                if v//4==end:
                    adj[v].append(4*n+side)
                    adj[4*n+side].append(v)
    return adj,points

@lru_cache(None)
def weights(g,t):
    adj,points=graph(*g)
    require(t in points,'invalid target')
    d={t:0}
    q=deque([t])
    while q:
        v=q.popleft()
        for u in adj[v]:
            if u not in d:
                d[u]=d[v]+1
                q.append(u)
    return tuple(2**(max(d.values())-d[x]) if x in d else 0 for x in adj)

@lru_cache(320000)
def reach(g,t,D):
    if t in D: return True
    w=weights(g,t)
    if sum(w[x] for x in D)<w[t]:return False
    for j in range(1,len(D)):
        x=D[j]
        if D[j-1]!=x or (j>1 and D[j-2]==x):continue
        rest=D[:j-1]+D[j+1:]
        for y in graph(*g)[0][x]:
            if reach(g,t,tuple(sorted(rest+(y,)))):return True
    return False

def finite():
    lines=read('Pieces').splitlines()
    count=0
    for i,line in enumerate(lines):
        if not line.startswith('theorem '):continue
        name=line.split()[1]
        p,n=map(int,re.search(r'(?:Works|Attains) (\d+) (\d+)',line).groups())
        data=line if 'Works' in line else lines[i+1]
        D=tuple(x-4 for x in ast.literal_eval(re.search(r'\[[0-9, ]+\]',data)[0]))
        g=(p,n,False)
        targets=graph(*g)[1]
        require(set(D)<=targets.keys() and all(reach(g,t,D) for t in targets),name)
        if 'Attains' in line:require(len(D)==int(line.split()[6]),name)
        count+=1
    require(count==24,'piece count')
    for p in range(2):
        g=(p,2,False)
        T=graph(*g)[1]
        for D in bags(T,4):
            require(any(not reach(g,t,D) for t in T),'length two')

def replay(p,m,L,R,k,lo,hi,line):
    stream=[int(x,16)-256 for x in re.findall(r'\\u([0-9a-fA-F]{4})',line)]
    used=cuts=nodes=depth=width=0
    def visit(l,r,s,A,X):
        nonlocal used,cuts,nodes,depth,width
        j=len(A)
        nodes+=1
        depth=max(depth,j)
        require(j<22,'exhausted depth')
        if j>=lo and (m-j)%4==0 and r==0:require(s>=0,'empty tail')
        if hi and j>=hi:return
        for c in range(r+1):
            x=l//2+c
            z=s+c-1
            for y in (2*(r-c),2*(r-c)+1):
                if z+val((p+j+1)%2,(m-j-1)%4,x,y)>=0:continue
                for b in bags(range(4),c):
                    u=stream[used]
                    used+=1
                    a=A+(b,)
                    if not u:
                        visit(x,y,z,a,X+(x,))
                        continue
                    w,i=divmod(u,64)
                    require(1<=w<=len(a) and i<4*w,'interval')
                    D=tuple(4*t+v for t,col in enumerate(a[-w:]) for v in col)
                    D+=(4*w,)*X[len(a)-w]+(4*w+1,)*y
                    require(not reach(((p+len(a)-w)%2,w,True),i,D),'failed exclusion')
                    cuts+=1
                    width=max(width,w)
    visit(L,R,-k,(),(L,))
    require(used==len(stream),'unused tokens')
    return used,cuts,nodes,depth,width

def main():
    finite()
    print('stage,p,m,L,R,k,lo,hi,tokens,failures,nodes,depth,width')
    core={tuple(map(int,s[2:].split(' =>')[0].split(','))):s for s in read('Tables').splitlines() if s.startswith('| ') and s[2].isdigit()}
    for p,m,l,r in product(range(2),range(4),range(8),range(8)):
        k=val(p,m,l,r)
        print('base',p,m,l,r,k,0,0,*replay(p,m,l,r,k,0,0,core.get((p,m,l,r),'')),sep=',',flush=True)
    cases=re.findall(r': Checked (\d+) (\d+) (\d+) (\d+) :=',read('Final'))
    require(len(cases)==19,'boundary claims')
    for case in cases:
        p,lo,hi,k=map(int,case)
        name=f'End{p}_{lo}'
        lines=read(name).splitlines() if (ROOT/(name+'.lean')).exists() else []
        for r in range(8):
            line=next((s for s in lines if s.startswith(f'| {r} =>')),'')
            result=(0,)*5 if val(p,lo%4,0,r)>=k else replay(p,lo%4,0,r,k,lo,hi,line)
            print('end',p,lo%4,0,r,k,lo,hi,*result,sep=',',flush=True)
if __name__=='__main__':main()
