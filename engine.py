import json,os
from random import Random
import urllib.request as U
ST=[-1]*128;JP=[-1]*128
for q in range(32):
 r,f=q>>2,2*(q&3)+(q>>2&1)
 for d in range(4):
  a,b=r+(1,-1)[d>1],f+(1,-1)[d%2==0]
  if 0<=a<8 and 0<=b<8:
   ST[q*4+d]=a*4+b//2
   c,e=a+(1,-1)[d>1],b+(1,-1)[d%2==0]
   if 0<=c<8 and 0<=e<8:JP[q*4+d]=c*4+e//2
A=(0,0,3,5,8,12,18,0);VM=[];VK=[]
for q in range(32):
 r,f=q>>2,2*(q&3)+(q>>2&1)
 v=A[r]+(3 if 2<=r<=5 and 2<=f<=5 else 0)-(f in(0,7))+(8 if r==0 and f in(2,6) else 4 if r==0 and f==4 else 0)
 VM+=[100+v];VK+=[165+3*(min(f,7-f)+min(r,7-r))-6]
G=Random(987654321)
Z=[G.getrandbits(64)for _ in range(128)]
ZS=G.getrandbits(64)
ZQ=[G.getrandbits(64)for _ in range(41)]
def jm(a,q,kg,d0,d1,oc,th,t,hi,M,C):
 y=0
 for d in range(d0,d1+1):
  l=JP[q*4+d]
  if l<0 or oc>>l&1:continue
  m=ST[q*4+d]
  if th>>m&1:
   y=1;t2=t|1<<m
   if not kg and(l>=28 if hi else l<4):M.append(a|l<<5|1024);C.append(t2)
   else:jm(a,l,kg,d0,d1,oc&~(1<<m),th&~(1<<m),t2,hi,M,C)
 if not y and t:M.append(a|q<<5);C.append(t)
def gn(b,w,k,s):
 u,v=(b,w)if s==0 else(w,b);oc=u|v;M=[];C=[];hi=s==0;m=u
 while m:
  x=m&-m;q=x.bit_length()-1;kg=k>>q&1
  d0,d1=(0,3)if kg else(0,1)if s==0 else(2,3)
  jm(q,q,kg,d0,d1,oc&~x,v,0,hi,M,C);m^=x
 if M:
  D=[];E=[];sn=set()
  for mv,cp in zip(M,C):
   if(mv,cp)not in sn:sn.add((mv,cp));D.append(mv);E.append(cp)
  return D,E
 m=u
 while m:
  x=m&-m;q=x.bit_length()-1;kg=k>>q&1
  d0,d1=(0,3)if kg else(0,1)if s==0 else(2,3)
  for d in range(d0,d1+1):
   t=ST[q*4+d]
   if t>=0 and not oc>>t&1:M.append(q|t<<5|(1024 if not kg and(t>=28 if hi else t<4)else 0));C.append(0)
  m^=x
 return M,C
def mk(b,w,k,s,mv,cp):
 f,t=mv&31,mv>>5&31;fb,tb=1<<f,1<<t;wk=k>>f&1
 if s==0:b=b^fb|tb;w&=~cp
 else:w=w^fb|tb;b&=~cp
 k&=~cp
 if wk:k^=fb|tb
 elif mv&1024:k|=tb
 return b,w,k
def ev(b,w,k,s):
 S=0;mt=0;m=b
 while m:
  x=m&-m;q=x.bit_length()-1
  if k>>q&1:S+=VK[q];mt+=165
  else:S+=VM[q];mt+=100
  m^=x
 m=w
 while m:
  x=m&-m;q=x.bit_length()-1
  if k>>q&1:S-=VK[31-q];mt-=165
  else:S-=VM[31-q];mt-=100
  m^=x
 t=mt*(24-(b|w).bit_count());S+=t//96 if t>=0 else-((-t)//96)
 return S if s==0 else-S
def hf(b,w,k,s,qt):
 h=ZQ[qt];m=b
 while m:
  x=m&-m;q=x.bit_length()-1;h^=Z[(k>>q&1)*32+q];m^=x
 m=w
 while m:
  x=m&-m;q=x.bit_length()-1;h^=Z[(2+(k>>q&1))*32+q];m^=x
 return h^(ZS if s else 0)
def ha(h,k,s,qt,mv,cp,nk):
 f,t=mv&31,mv>>5&31
 h^=Z[(s*2+(k>>f&1))*32+f]^Z[(s*2+(nk>>t&1))*32+t]^ZS^ZQ[qt]^ZQ[0 if cp else qt+1]
 c=cp
 while c:
  x=c&-c;q=x.bit_length()-1;h^=Z[((s^1)*2+(k>>q&1))*32+q];c^=x
 return h
TT={};KL={};HI=[0]*2048;ND=0;LM=0;SP=0
class X(Exception):pass
def ng(dp,al,be,pl,b,w,k,s,qt,h,gp):
 global ND
 ND+=1
 if ND>=LM:raise X
 if qt>=40 or gp>=400:return 0
 M,C=gn(b,w,k,s)
 if not M:return-100000+pl
 cap=C[0]!=0
 if dp<=0 and not cap:return ev(b,w,k,s)
 if dp<0:dp=0
 tm=-1;e=TT.get(h)
 if e:
  ed,ef,es,em=e
  if ed>=dp:
   v=es-pl if es>99000 else es+pl if es<-99000 else es
   if ef==0 or ef==1 and v>=be or ef==2 and v<=al:return v
  tm=em
 O=[];kk=KL.get(pl,());bs=s*1024
 for mv,cp in zip(M,C):
  if mv==tm:key=1<<42
  elif cp:key=(1<<30)+(cp&k).bit_count()*330+cp.bit_count()*100
  elif mv&1024:key=1<<20
  elif mv in kk:key=(1<<10)+(2 if mv==kk[0]else 1)
  else:key=HI[bs+(mv&1023)]
  O.append((-key,mv,cp))
 O.sort()
 a0=al;bst=-100001;bm=O[0][1];fst=1
 for _,mv,cp in O:
  nb,nw,nk=mk(b,w,k,s,mv,cp)
  nh=ha(h,k,s,qt,mv,cp,nk);nq=0 if cp else qt+1
  if fst:v=-ng(dp-1,-be,-al,pl+1,nb,nw,nk,s^1,nq,nh,gp+1);fst=0
  else:
   v=-ng(dp-1,-al-1,-al,pl+1,nb,nw,nk,s^1,nq,nh,gp+1)
   if al<v<be:v=-ng(dp-1,-be,-al,pl+1,nb,nw,nk,s^1,nq,nh,gp+1)
  if v>bst:bst=v;bm=mv
  if v>al:al=v
  if al>=be:
   if not cp and not mv&1024:
    cur=KL.get(pl,())
    if not cur or cur[0]!=mv:KL[pl]=(mv,cur[0]if cur else-1)
    HI[bs+(mv&1023)]+=dp*dp+1
   break
 fl=2 if bst<=a0 else 1 if bst>=be else 0
 TT[h]=(dp,fl,bst+pl if bst>99000 else bst-pl if bst<-99000 else bst,bm)
 return bst
def ch(b,w,k,s,qt,gp):
 global ND,LM,SP
 M,C=gn(b,w,k,s)
 if len(M)==1:return M[0],C[0]
 if len(TT)>700000:TT.clear()
 h=hf(b,w,k,s,qt);pc=(b|w).bit_count()
 cap=14000 if pc>=20 else 18000 if pc>=13 else 26000 if pc>=7 else 40000
 rem=500000-SP
 if rem<cap:cap=max(3000,rem)
 O=list(zip(M,C));bm,bc=O[0];n0=ND
 for dp in range(1,41):
  LM=n0+(1<<40)if dp==1 else n0+cap
  al=-100001;sc=[]
  try:
   for mv,cp in O:
    nb,nw,nk=mk(b,w,k,s,mv,cp)
    v=-ng(dp-1,-100001,-al,1,nb,nw,nk,s^1,0 if cp else qt+1,ha(h,k,s,qt,mv,cp,nk),gp+1)
    sc.append((v,mv,cp))
    if v>al:al=v
  except X:break
  sc.sort(key=lambda t:-t[0]);O=[(mv,cp)for _,mv,cp in sc];bm,bc=O[0]
  if sc[0][0]>99000:break
 SP+=ND-n0
 return bm,bc
EU=os.environ["MAKEFUN_ENV_URL"]
def post(p,b):
 rq=U.Request(EU+p,data=json.dumps(b).encode(),headers={"content-type":"application/json"})
 return json.loads(U.urlopen(rq).read())
def parse(P):
 f=P.split();b=w=k=0
 for i,c in enumerate(f[0]):
  if c==".":continue
  if c in"bB":b|=1<<i
  else:w|=1<<i
  if c<"a":k|=1<<i
 return b,w,k,0 if f[1]=="b"else 1,int(f[2])
def sqi(n):return(int(n[1])-1)*4+(ord(n[0])-97)//2
def mid(a,b):
 ra,rb=a//4,b//4
 return(ra+rb)//2*4+(2*(a&3)+ra%2+2*(b&3)+rb%2)//4
def mstr(L,mv,cp):
 f,t=mv&31,mv>>5&31
 for s in L:
  Q=[sqi(s[i:i+2])for i in range(0,len(s),2)]
  if Q[0]!=f or Q[-1]!=t:continue
  cm=0
  for a,b in zip(Q,Q[1:]):
   if abs(a//4-b//4)==2:cm|=1<<mid(a,b)
  if cm==cp:return s
 return L[0]
last=-1
while 1:
 g=post("/game",{})
 if g["status"]=="done":break
 if g["game"]!=last:last=g["game"];SP=0;KL.clear();HI=[0]*2048
 while g["status"]=="your_move":
  b,w,k,s,qt=parse(g["position"])
  mv,cp=ch(b,w,k,s,qt,g["plies"])
  g=post("/move",{"game":g["game"],"move":mstr(g["legal_moves"],mv,cp)})
