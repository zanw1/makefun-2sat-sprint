import os,gc
gc.disable()
class N(list):
 __slots__=("neg","val")
OFF=[]
POS=[N(())];NEG=[N(())]
POS[0].neg=NEG[0];NEG[0].neg=POS[0];POS[0].val=NEG[0].val=OFF
NB=[None]*65536;CLEAR={}
ONES=int.from_bytes(b"\x01"*24576,"little");MASK15=ONES*15
DEL=bytes(range(100))
TARJAN="""
import sys
sys.setrecursionlimit(10000)
def tarjan(n):
 for v in range(1,n+1):POS[v].val=v;NEG[v].val=-v
 ix=[0]*4001;low=[0]*4001;comp=[-1]*4001;on=bytearray(4001);path=[];st=[1,0,False]
 def dfs(v):
  d=v.val;ix[d]=low[d]=st[0];st[0]+=1;path.append(v);on[d]=1
  for w in v.neg:
   e=w.val;i=ix[e]
   if not i:
    dfs(w)
    if low[e]<low[d]:low[d]=low[e]
   elif on[e] and i<low[d]:low[d]=i
  if low[d]==ix[d]:
   c=st[1]
   while True:
    w=path.pop();e=w.val;on[e]=0
    if comp[-e]==c:st[2]=True
    comp[e]=c
    if w is v:break
   st[1]=c+1
 for pool,sg in ((POS,1),(NEG,-1)):
  for vi in range(1,n+1):
   s=pool[vi]
   if not ix[sg*vi] and s.neg:
    dfs(s)
    if st[2]:return False
 return True
"""
BT="""
def build_touched(seg,tch):
 nb=NB;it=iter(seg)
 for ea,eb,ec,ed in zip(it,it,it,it):
  a=nb[ea];b=nb[eb]
  if not a:tch.append(a)
  if not b:tch.append(b)
  a.append(b);b.append(a)
  a=nb[ec];b=nb[ed]
  if not a:tch.append(a)
  if not b:tch.append(b)
  a.append(b);b.append(a)
 if (len(seg)>>1)&1:
  a=nb[seg[-2]];b=nb[seg[-1]]
  if not a:tch.append(a)
  if not b:tch.append(b)
  a.append(b);b.append(a)
"""
def hd(c):
 r=65535^c;h=r>>8
 return (h&15)*1000+(h>>4)*100+(r&255)
def parse(data):
 if data[-1:]!=b"\n":data+=b"\n"
 parts=[];i=0;size=len(data);carry=b""
 while i<size:
  take=24576-len(carry)
  chunk=carry+data[i:i+take] if carry else data[i:i+take]
  i+=take;s=len(chunk)
  if i<size:
   k=chunk.rfind(b" ");k2=chunk.rfind(b"\n")
   if k2>k:k=k2
   carry=chunk[k+1:]
  elif s<24576:
   chunk+=b"0"*(24576-s);s=24576
  x=int.from_bytes(chunk,"little")
  isdig=(x>>4)&ONES
  t=ONES^isdig;sign=x&t;sep=t^sign
  F=isdig*255
  d=(x&MASK15)&F
  P=((d*2561)&F)<<8
  J=(sep>>24)&isdig&(isdig>>8)
  U=((P|(d<<4))&(J*255))<<32
  L=sep*65535
  S=((F+(sign<<8))&sep)<<10
  val=L^P^U^S
  parts.append(val.to_bytes(s+1,"little").translate(None,DEL))
 return memoryview(b"".join(parts)).cast("H")
def probe(m,cap,roots):
 M=[None];budget=16*m+8192;fwork=0;assigned=0
 for v in filter(None,roots):
  if not v.neg or v.val or v.neg.val:continue
  lit=v;flipped=False
  while True:
   lit.val=M;q=[lit.neg]
   for f in q:
    for b in f:
     if b.val:continue
     g=b.neg
     if g.val:break
     b.val=M;q.append(g)
    else:continue
    break
   else:
    if cap is not None:
     assigned+=len(q)
     if assigned>cap:
      M.clear();return None
    break
   if flipped:
    M.clear();return False
   flipped=True;fwork+=len(q)
   if fwork>budget:
    M.clear();raise OverflowError
   for g in q:g.neg.val=OFF
   lit=lit.neg
 M.clear();return True
def build(seg):
 nb=NB;it=iter(seg)
 for ea,eb,ec,ed in zip(it,it,it,it):
  a=nb[ea];b=nb[eb];a.append(b);b.append(a)
  a=nb[ec];b=nb[ed];a.append(b);b.append(a)
 if (len(seg)>>1)&1:
  a=nb[seg[-2]];b=nb[seg[-1]];a.append(b);b.append(a)
def main():
 d=os.environ.get("MAKEFUN_INPUT_DIR","/input")
 o=os.environ.get("MAKEFUN_OUTPUT_DIR","/output")
 try:names=[x for x in os.listdir(d) if x.endswith(".in")]
 except OSError:names=[]
 ip=op=None
 if names:
  name=min(names);ip=os.path.join(d,name)
  if os.path.isdir(o):op=os.path.join(o,name[:-3]+".out")
 data=open(ip,"rb").read() if ip is not None else os.fdopen(0,"rb").read()
 toks=parse(data)
 out=[];pn=0;pm=0;p=1;total=hd(toks[0]);nb=NB;rc={};tch=None
 for _ in range(total):
  n=hd(toks[p]);m=hd(toks[p+1])
  if m<=2:
   if m==2 and toks[p+2]==toks[p+3] and toks[p+4]==toks[p+5] and toks[p+2]^toks[p+4]==1024:
    out.append("UNSAT")
   else:out.append("SAT")
   p+=2+2*m;continue
  if tch is not None:
   any(map(list.clear,tch));tch=None;pn=0
  elif pn:
   lst=CLEAR.get(pn)
   if lst is None:
    lst=POS[1:pn+1]+NEG[1:pn+1];CLEAR[pn]=lst
   if pm<pn:any(map(list.clear,filter(None,lst)))
   else:any(map(list.clear,lst))
  if n>=len(POS):
   v0=len(POS);k=n+1-v0
   na=list(map(N,[()]*k));nb2=list(map(N,[()]*k))
   POS.extend(na);NEG.extend(nb2);v=v0
   for a,b in zip(na,nb2):
    a.neg=b;b.neg=a;a.val=b.val=OFF
    q,lo=divmod(v,100)
    code=65535^((((q%10)<<4)|(q//10))<<8|lo)
    nb[code]=a;nb[code^1024]=b;v+=1
  pn=n;pm=m
  try:
   if 2*m<n:
    tch=[]
    if "build_touched" not in globals():exec(BT,globals())
    build_touched(toks[p+2:p+2+2*m],tch)
    r=probe(m,None,tch)
    out.append("SAT" if r else "UNSAT")
   else:
    roots=rc.get(n)
    if roots is None:
     roots=POS[1:n+1];rc[n]=roots
    if m>=2*n:
     k=5*n//4
     build(toks[p+2:p+2+2*k])
     try:r=probe(k,n>>3,roots)
     except OverflowError:r=None
     if r is False:
      out.append("UNSAT");p+=2+2*m;continue
     build(toks[p+2+2*k:p+2+2*m])
    else:build(toks[p+2:p+2+2*m])
    r=probe(m,None,roots)
    out.append("SAT" if r else "UNSAT")
  except OverflowError:
   if "tarjan" not in globals():exec(TARJAN,globals())
   r=tarjan(n)
   for v in POS[1:n+1]+NEG[1:n+1]:v.val=OFF
   out.append("SAT" if r else "UNSAT")
  p+=2+2*m
 text=("\n".join(out)+"\n").encode()
 if op is not None:
  fd=os.open(op,os.O_WRONLY|os.O_CREAT|os.O_TRUNC,0o644);os.write(fd,text)
 else:os.write(1,text)
 os._exit(0)
main()
