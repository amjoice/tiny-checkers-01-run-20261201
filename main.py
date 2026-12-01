import json,os,urllib.request as U,urllib.error as E
V=os.getenv("MAKEFUN_ENV_URL")
S=[-1]*128;J=S[:]
DR=[1,1,-1,-1];DF=[-1,1,-1,1];ADV=[0,1,3,6,10,15,22,0];MP=[0]*32;KP=MP[:]
for q in range(32):
 r=q>>2;f=(q&3)*2+(r&1)
 for d in range(4):
  r1=r+DR[d];f1=f+DF[d]
  if 0<=r1<8 and 0<=f1<8:S[q*4+d]=r1*4+(f1>>1)
  r2=r1+DR[d];f2=f1+DF[d]
  if 0<=r2<8 and 0<=f2<8:J[q*4+d]=r2*4+(f2>>1)
 m=ADV[r]
 if 1<r<6 and 1<f<6:m+=4
 if f%7==0:m-=2
 if r==0:m+=8 if f in(2,6)else 4*(f==4)
 MP[q]=m;KP[q]=4*(min(f,7-f)+min(r,7-r))-8
def bt(m):
 while m:q=(m&-m).bit_length()-1;m&=m-1;yield q
MT=10**5
TT={};HIS=[0]*2048
C=[0,0];LIM=12000
def gen(b,w,k,s):
 us,tm=(b,w)if s==0 else(w,b);occ=us|tm
 cr=15<<28*(s==0);mf=2*(s!=0);out=[]
 def jmp(st,q,kg,o2,t2,tk,pt):
  an=False;ds=range(4)if kg else range(mf,mf+2)
  for d in ds:
   ld=J[q*4+d]
   if ld<0 or o2>>ld&1:continue
   md=S[q*4+d]
   if not t2>>md&1:continue
   an=True;t=tk|1<<md
   if not kg and cr>>ld&1:out.append((st,ld,t,1,pt+(ld,)))
   else:jmp(st,ld,kg,o2&~(1<<md),t2&~(1<<md),t,pt+(ld,))
  if not an and tk:out.append((st,q,tk,0,pt))
 for q in bt(us):jmp(q,q,k>>q&1,occ&~(1<<q),tm,0,(q,))
 if out:return out
 for q in bt(us):
  kg=k>>q&1
  for d in(range(4)if kg else range(mf,mf+2)):
   to=S[q*4+d]
   if to>=0 and not occ>>to&1:out.append((q,to,0,0 if kg else cr>>to&1,(q,to)))
 return out
def do(b,w,k,s,q,mv):
 fr,to,cp,cw,_=mv;us,tm=(b,w)if s==0 else(w,b);wk=k>>fr&1
 us=us&~(1<<fr)|1<<to;tm&=~cp;k&=~cp
 if wk:k=k&~(1<<fr)|1<<to
 elif cw:k|=1<<to
 if s==0:b,w=us,tm
 else:b,w=tm,us
 return b,w,k,1-s,0 if cp else q+1
def ev(b,w,k,s):
 sc=0;mt=0;occ=b|w
 for mm,sg in((b,1),(w,-1)):
  for q in bt(mm):
   kg=k>>q&1;qq=q if sg>0 else 31-q;v=150+KP[qq]if kg else 100+MP[qq]
   mt+=sg*(150 if kg else 100);sc+=sg*v
   for d in(range(4)if kg else range(1-sg,3-sg)):
    to=S[q*4+d]
    if to>=0 and not occ>>to&1:sc+=2*sg
 sc+=mt*(24-b.bit_count()-w.bit_count())//96
 return sc if s==0 else -sc
def sr(b,w,k,s,q,dp,al,be,pl):
 C[0]+=1
 if C[0]>=LIM:C[1]=1;return 0
 if q>=40:return 0
 mv=gen(b,w,k,s)
 if not mv:return -MT+pl
 if dp<=0 and not mv[0][2]:return ev(b,w,k,s)
 dp=max(dp,0)
 key=b|w<<32|k<<64|s<<96|q<<97;e=TT.get(key);tm=e[3]if e else None
 if e and e[0]>=dp and(e[2]==0 or e[2]==1 and e[1]>=be or e[2]==2 and e[1]<=al):return e[1]
 def od(m):
  fr,to,cp,cw,_=m
  if m[:3]==tm:return 1<<30
  if cp:return(1<<28)+cp.bit_count()*400+(cp&k).bit_count()*200+cw
  if cw:return 1<<27
  return HIS[s*1024+fr*32+to]
 mv.sort(key=od,reverse=True)
 a0=al;bs=-MT-1;bm=mv[0]
 for i,m in enumerate(mv):
  nb,nw,nk,ns,nq=do(b,w,k,s,q,m);rd=dp-1-(i>2 and dp>2 and not m[2]and not m[3])
  if i==0:sc=-sr(nb,nw,nk,ns,nq,rd,-be,-al,pl+1)
  else:
   sc=-sr(nb,nw,nk,ns,nq,rd,-al-1,-al,pl+1)
   if al<sc<be:sc=-sr(nb,nw,nk,ns,nq,dp-1,-be,-al,pl+1)
  if C[1]:return 0
  if sc>bs:bs=sc;bm=m
  if sc>al:al=sc
  if al>=be:
   if not m[2]and not m[3]:HIS[s*1024+m[0]*32+m[1]]+=dp*dp+1
   break
 TT[key]=dp,bs,(bs<=a0)*2+(bs>=be),bm[:3]
 return bs
def nm(q):return"abcdefgh"[(q&3)*2+((q>>2)&1)]+str((q>>2)+1)
def choose(pos,legal):
 bd,sd,q=pos.split();s=sd=="w";q=int(q)
 b=w=k=0
 for i,c in enumerate(bd):b|=(c in"bB")<<i;w|=(c in"wW")<<i;k|=c.isupper()<<i
 mv=gen(b,w,k,s)
 if len(mv)==1:best=mv[0]
 else:
  C[0]=C[1]=0;TT.clear();best=mv[0]
  for dp in range(1,21):
   bs=-MT-1;bm=None;al=-MT-1
   for m in mv:
    nb,nw,nk,ns,nq=do(b,w,k,s,q,m)
    sc=-sr(nb,nw,nk,ns,nq,dp-1,-MT-1,-al,1)
    if C[1]:break
    if sc>bs:bs=sc;bm=m
    if sc>al:al=sc
   if C[1]:break
   best=bm;mv.sort(key=lambda m:m!=bm)
   if bs>=MT-160:break
 ms="".join(nm(x)for x in best[4])
 if ms in legal:return ms
 return next((L for L in legal if L[:2]==ms[:2]and L[-2:]==ms[-2:]),legal[0])
def post(p,body):return json.load(U.urlopen(U.Request(V+p,data=json.dumps(body).encode())))
while True:
 g=post("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  mv=choose(g["position"],g["legal_moves"])
  try:g=post("/move",{"game":g["game"],"move":mv})
  except E.HTTPError:g=post("/move",{"game":g["game"],"move":g["legal_moves"][0]})
