// the app's photo search, for the library page. Made from index.html by the build: change it there, not here
(()=>{
let D=[];const EL={textContent:'',innerHTML:''},$=()=>EL,S={},fdShow=()=>{},fdDraw=()=>{};
function homog(s,d){
const A=[];for(let i=0;i<4;i++){const[x,y]=s[i],[u,v]=d[i];A.push([x,y,1,0,0,0,-u*x,-u*y,u],[0,0,0,x,y,1,-v*x,-v*y,v])}
for(let c=0;c<8;c++){let p=c;for(let r=c+1;r<8;r++)if(Math.abs(A[r][c])>Math.abs(A[p][c]))p=r;[A[c],A[p]]=[A[p],A[c]];if(Math.abs(A[c][c])<1e-12)return null;
for(let r=0;r<8;r++)if(r!==c){const f=A[r][c]/A[c][c];for(let k=c;k<9;k++)A[r][k]-=f*A[c][k]}}
return A.map((r,i)=>r[8]/r[i]).concat(1);
}
const mapPt=(m,x,y)=>{const w=m[6]*x+m[7]*y+m[8];return[(m[0]*x+m[1]*y+m[2])/w,(m[3]*x+m[4]*y+m[5])/w,w]};
const FW=64,FH=128,FC=8,FO=8,FN=1024;
function imGrid(m,g,W,H){ // sample the marked area to a straight 66x130 picture
const w=FW+2,h=FH+2,o=new Float32Array(w*h),n=3;
for(let j=0;j<h;j++)for(let i=0;i<w;i++){let s=0;
for(let v=0;v<n;v++)for(let u=0;u<n;u++){const a=(i-1+(u+.5)/n)/FW,b=(j-1+(v+.5)/n)/FH,z=m[6]*a+m[7]*b+m[8];
let x=(m[0]*a+m[1]*b+m[2])/z-.5,y=(m[3]*a+m[4]*b+m[5])/z-.5;x=x<0?0:x>W-1.001?W-1.001:x;y=y<0?0:y>H-1.001?H-1.001:y;
const X=x|0,Y=y|0,k=Y*W+X,p=x-X,r=y-Y;s+=(g[k]*(1-p)+g[k+1]*p)*(1-r)+(g[k+W]*(1-p)+g[k+W+1]*p)*r}
o[j*w+i]=s/(n*n)}
return o}
function imFeat(o){
const w=FW+2,cx=FW/FC,cy=FH/FC,f=new Float32Array(FN);
for(let j=0;j<FH;j++)for(let i=0;i<FW;i++){const k=(j+1)*w+i+1,dx=o[k+1]-o[k-1],dy=o[k+w]-o[k-w],mg=Math.sqrt(dx*dx+dy*dy);if(mg<1e-3)continue;
let t=Math.atan2(dy,dx)/Math.PI;if(t<0)t+=1;t*=FO;const b=Math.floor(t),e=t-b,b0=b%FO,b1=(b+1)%FO;
const x=(i+.5)/FC-.5,y=(j+.5)/FC-.5,X=Math.floor(x),Y=Math.floor(y),p=x-X,r=y-Y;
for(let v=0;v<2;v++)for(let u=0;u<2;u++){const A=X+u,B=Y+v;if(A<0||B<0||A>=cx||B>=cy)continue;const q=mg*(u?p:1-p)*(v?r:1-r),c=(B*cx+A)*FO;f[c+b0]+=q*(1-e);f[c+b1]+=q*e}}
const en=new Float32Array(cx*cy);let tot=0;for(let c=0;c<en.length;c++){let s=0;for(let b=0;b<FO;b++)s+=f[c*FO+b];en[c]=s;tot+=s}
const fl=.25*tot/en.length+1e-6,O=new Float32Array(FN);
for(let y=0;y<cy;y++)for(let x=0;x<cx;x++){let s=0,n=0;for(let v=-1;v<2;v++)for(let u=-1;u<2;u++){const A=x+u,B=y+v;if(A<0||B<0||A>=cx||B>=cy)continue;s+=en[B*cx+A];n++}
s=s/n+fl;const c=(y*cx+x)*FO;for(let b=0;b<FO;b++)O[c+b]=Math.sqrt(f[c+b]/s)}
return O}
const UQ=[[0,0],[1,0],[1,1],[0,1]],FD={im:null,g:null,q:null,drag:-1,run:0};
const FREG=[];for(const R of[[0,0,1,1],[0,0,.5,1],[.5,0,.5,1]])for(const a of[-.03,0,.03,.06])for(const b of[0,.03])for(const d of(R[2]<1?[-.03,0,.03]:[0]))FREG.push([R[0]+(a+d)*R[2],R[1]+b,R[2]*(1-2*a),1-2*b]);
// the door in the photo can be longer, shorter or cropped compared with the drawing
for(const R of[[0,0,1,1],[0,0,.5,1],[.5,0,.5,1]]){for(const[y,k]of[[0,.9],[.1,.9],[.05,.9],[0,.82],[.18,.82],[.09,.82],[-.06,1.12],[0,1.12],[-.12,1.12]])FREG.push([R[0],y,R[2],k])}for(const[x,k]of[[0,.88],[.12,.88],[-.08,1.16]])FREG.push([x,0,k,1]);
let fdIx;
function fdLoad(){return fdIx||(fdIx=fetch('../find.bin?v=261226e').then(r=>{if(!r.ok)throw 0;return r.arrayBuffer()}).then(b=>{
const h=new Uint32Array(b,0,2),N=h[0],K=h[1];let o=8;const mu=new Float32Array(b,o,FN);o+=FN*4;const sc=new Float32Array(b,o,K);o+=K*4;const id=new Uint16Array(b,o,N);o+=N*2;
const P=new Int8Array(b,o,K*FN);o+=K*FN;const I=new Int8Array(b,o,N*K),nr=new Float32Array(N);for(let i=0;i<N;i++){let s=0;for(let k=0;k<K;k++)s+=I[i*K+k]**2;nr[i]=1/Math.sqrt(s||1)}
return{N,K,mu,sc,id,P,I,nr,N0:N}}).then(lnMix).catch(e=>{fdIx=null;throw e}))}
// ---- the search learns from customers: a photo whose design was confirmed becomes one more example of that design.
// Only a 256-number print of the photo and the design's file code are stored, never the photo.
const LN_URL='https://frtmcrvcgxthmoktduki.supabase.co/rest/v1/rpc/',LN_KEY='sb_publishable_laSd3KKMKGv70glwGdgehA_JgSG79nK';
const lnCall=(f,b,ms)=>{const c=new AbortController(),t=setTimeout(()=>c.abort(),ms);return fetch(LN_URL+f,{method:'POST',headers:{apikey:LN_KEY,'Content-Type':'application/json'},body:JSON.stringify(b),signal:c.signal}).finally(()=>clearTimeout(t))};
function lnVec(t){const b=atob(t),v=new Float32Array(b.length);let q=0;for(let k=0;k<v.length;k++){v[k]=b.charCodeAt(k)<<24>>24;q+=v[k]*v[k]}q=1/Math.sqrt(q||1);return v.map(x=>x*q)}
function lnAdd(X,rows){
const K=X.K,all=rows.filter(r=>r&&D[r.n-1]&&typeof r.v==='string'&&r.v.length===344),ok=all.filter(r=>r.k!=='no'),L=ok.length;(X.neg=X.neg||[]).push(...all.filter(r=>r.k==='no').map(r=>({n:r.n,v:lnVec(r.v)})));if(!L)return X;const N=X.N+L,id=new Uint16Array(N),I=new Int8Array(N*K),nr=new Float32Array(N),off=new Float32Array(N);
id.set(X.id);I.set(X.I);nr.set(X.nr);if(X.off)off.set(X.off);
ok.forEach((r,j)=>{const i=X.N+j,b=atob(r.v);let q=0;for(let k=0;k<K;k++){const c=b.charCodeAt(k)<<24>>24;I[i*K+k]=c;q+=c*c}id[i]=r.n;nr[i]=1/Math.sqrt(q||1);off[i]=r.k==='yes'?.03:.09});
X.N=N;X.id=id;X.I=I;X.nr=nr;X.off=off;return X}
async function lnMix(X){try{const r=await lnCall('learn_get',{},2500);if(r.ok)lnAdd(X,await r.json())}catch(e){}return X}
function lnPrint(X,f){const v=new Float32Array(X.K);let m=1e-9;for(let k=0;k<X.K;k++){let s=0;const o=k*FN;for(let j=0;j<FN;j++)s+=(f[j]-X.mu[j])*X.P[o+j];v[k]=s*X.sc[k];m=Math.max(m,Math.abs(v[k]))}
let t='';for(let k=0;k<X.K;k++)t+=String.fromCharCode(Math.round(v[k]/m*127)&255);return btoa(t)}
function lnSave(kind){
const v=FD.print,n=S.n;if(S.from!=='find'||!v||FD.sent===n+kind+v)return;FD.sent=n+kind+v;
let d='';try{d=localStorage.getItem('aem_dev')||'';if(!d){d=Array.from(crypto.getRandomValues(new Uint8Array(12)),x=>x.toString(16).padStart(2,'0')).join('');localStorage.setItem('aem_dev',d)}}catch(e){d='x'+Date.now()+'x'}
fdLoad().then(X=>lnAdd(X,[{n,v,k:kind}])).catch(()=>{});lnCall('learn_add',{p_n:n,p_v:v,p_kind:kind,p_dev:d},8000).catch(()=>{})}
function fdScore(X,f,best){
const{N,K,mu,sc,P,I,nr}=X,v=new Float32Array(K),d=new Float32Array(FN);for(let j=0;j<FN;j++)d[j]=f[j]-mu[j];
let n=0;for(let k=0;k<K;k++){let s=0;const o=k*FN;for(let j=0;j<FN;j++)s+=d[j]*P[o+j];v[k]=s*sc[k];n+=v[k]*v[k]}n=1/Math.sqrt(n||1);
for(let i=0,o=0;i<N;i++,o+=K){let s=0;for(let k=0;k<K;k++)s+=v[k]*I[o+k];s*=n*nr[i];if(s>best[i])best[i]=s}
}
function fdFlip(f){const o=new Float32Array(FN);for(let c=0;c<FN;c+=64)for(let x=0;x<8;x++)for(let b=0;b<8;b++)o[c+x*8+b]=f[c+(7-x)*8+(8-b)%8];return o}
// a photo has glare, shade and colours: flatten the light and push it to clear black and white, each area on its own
function imFlat(g,q){
const{d,w,h}=g,xs=q.map(p=>p[0]),wd=Math.max(...xs)-Math.min(...xs),r=Math.max(4,Math.round(wd*.07)),S=new Float64Array((w+1)*(h+1)),Q=new Float64Array((w+1)*(h+1)),W=w+1;
for(let j=0;j<h;j++){let a=0,b=0;for(let i=0;i<w;i++){const v=d[j*w+i];a+=v;b+=v*v;S[(j+1)*W+i+1]=S[j*W+i+1]+a;Q[(j+1)*W+i+1]=Q[j*W+i+1]+b}}
const o=new Float32Array(w*h);
for(let j=0;j<h;j++){const y0=Math.max(0,j-r),y1=Math.min(h,j+r+1);for(let i=0;i<w;i++){const x0=Math.max(0,i-r),x1=Math.min(w,i+r+1),n=(x1-x0)*(y1-y0),f=(A)=>A[y1*W+x1]-A[y0*W+x1]-A[y1*W+x0]+A[y0*W+x0];
const m=f(S)/n,s=Math.sqrt(Math.max(0,f(Q)/n-m*m)),t=(d[j*w+i]-m)/(s+.025);o[j*w+i]=1/(1+Math.exp(-3*t))}}
return{d:o,w,h}}
// areas left out one at a time, so a hidden or badly lit part does not spoil a design whose other parts agree
const FDM=[[0,0,8,8],[0,8,8,16],[0,0,4,16],[4,0,8,16],[0,0,5,8],[3,0,8,8],[0,8,5,16],[3,8,8,16],[0,4,5,11],[3,4,8,11]];
// the drawing can be lying on its side or upside down: a quick look at the four turns, then the full search on the best one
const fdTurn=(q,r)=>q.map((_,i)=>q[(i+r)%4]);
// where the photo is full of cut-out pattern: the busiest areas, as four-cornered shapes
function fdSpot(g){
const{d,w,h}=g,c=Math.max(4,Math.round(Math.max(w,h)/110)),W=Math.floor(w/c),H=Math.floor(h/c),E=new Float32Array(W*H),out=[];
for(let y=1;y<H*c-1;y++)for(let x=1;x<W*c-1;x++){const k=y*w+x,m=Math.abs(d[k+1]-d[k-1])+Math.abs(d[k+w]-d[k-w]);if(m>.12)E[(y/c|0)*W+(x/c|0)]+=Math.min(m,.6)}
const B=new Float32Array(W*H);for(let y=0;y<H;y++)for(let x=0;x<W;x++){let s=0,n=0;for(let v=-2;v<3;v++)for(let u=-2;u<3;u++){const X=x+u,Y=y+v;if(X<0||Y<0||X>=W||Y>=H)continue;s+=E[Y*W+X];n++}B[y*W+x]=s/n}
const so=Float32Array.from(B).sort(),hi=so[Math.floor(so.length*.93)];if(!(hi>0))return out;
for(const th of[.55,.35,.75]){const L=new Int32Array(W*H);let id=0,bst=null;
for(let i=0;i<W*H;i++){if(L[i]||B[i]<hi*th)continue;id++;const st=[i],P=[];L[i]=id;while(st.length){const k=st.pop(),x=k%W,y=k/W|0;P.push([x,y]);for(const[u,v]of[[1,0],[-1,0],[0,1],[0,-1]]){const X=x+u,Y=y+v,q=Y*W+X;if(X<0||Y<0||X>=W||Y>=H||L[q]||B[q]<hi*th)continue;L[q]=id;st.push(q)}}if(!bst||P.length>bst.length)bst=P}
if(!bst||bst.length<W*H*.03)continue;
const f=(k)=>bst.reduce((a,p)=>k(p)>k(a)?p:a),q=[f(p=>-p[0]-p[1]),f(p=>p[0]-p[1]),f(p=>p[0]+p[1]),f(p=>-p[0]+p[1])],m=[q.reduce((s,p)=>s+p[0],0)/4,q.reduce((s,p)=>s+p[1],0)/4];
for(const gr of[0,-1.5]){const z=q.map((p,i)=>[(p[0]+(i===1||i===2?1:0)+(i===1||i===2?gr:-gr))*c,(p[1]+(i>1?1:0)+(i>1?gr:-gr))*c]);if(z[1][0]-z[0][0]>c*6&&z[3][1]-z[0][1]>c*6)out.push(z)}
}return out}
// nobody has marked the door yet: try many places and sizes in the photo and start on the one that agrees best with the catalog
async function fdScan(X,run){
const W=FD.g.w,H=FD.g.h,g=imFlat(FD.g,[[0,0],[W,0],[W,H],[0,H]]);let t=performance.now(),best=null;const seen=[];
const val=q=>{const h=homog(UQ,q);if(!h)return -1;const f=imFeat(imGrid(h,g.d,W,H)),b=new Float32Array(X.N).fill(-1);fdScore(X,f,b);let v=-1;for(let i=0;i<X.N;i++)if(b[i]>v)v=b[i];return v};
const box=(x,y,w,h)=>[[x,y],[x+w,y],[x+w,y+h],[x,y+h]];
const go=async(q,r)=>{const v=val(q);if(r)seen.push([v,r]);if(!best||v>best[0])best=[v,q,r];if(performance.now()-t>40){await new Promise(z=>setTimeout(z));t=performance.now();if(run!==FD.run)throw 0}return v};
const v0=await go(FD.q,null);let bq=null;
const sp=[];for(const q of fdSpot(FD.g))sp.push([await go(q,null),q]);sp.sort((a,b)=>b[0]-a[0]);
for(const[v2,q2]of sp.slice(0,2)){let v=v2,c=q2;for(const s of[.05,.02])for(let n=0;n<2;n++){let up=0;const L=Math.hypot(c[2][0]-c[0][0],c[2][1]-c[0][1])*s;
for(const ix of[[0],[1],[2],[3],[0,1],[1,2],[2,3],[3,0]])for(const[dx,dy]of ix.length<2?[[L,0],[-L,0],[0,L],[0,-L]]:ix[0]%2?[[L,0],[-L,0]]:[[0,L],[0,-L]]){const z=c.map((p,i)=>ix.includes(i)?[p[0]+dx,p[1]+dy]:p),y=await go(z,null);if(y>v){v=y;c=z;up=1}}if(!up)break}if(!bq||v>bq[0])bq=[v,c];if(v>.75)break}
const T1=performance.now();if(bq&&bq[0]>.66)return bq[1].map(p=>[Math.min(W,Math.max(0,p[0])),Math.min(H,Math.max(0,p[1]))]);
for(const k of[1,.9,.8,.7,.6,.5])for(const a of[.36,.45,.6,.8,1.1]){const h=H*k,w=h*a;if(w>W*1.02||w<W*.16)continue;if(performance.now()-T1>2500)break;const nx=w>W*.9?[.5]:w>W*.6?[.3,.5,.7]:[.2,.35,.5,.65,.8],ny=k>.95?[.5]:k>.75?[.1,.5,.9]:[.1,.35,.6,.9];
for(const u of nx)for(const v of ny)await go(box((W-w)*u,(H-h)*v,w,h),[(W-w)*u,(H-h)*v,w,h])}
seen.sort((a,b)=>b[0]-a[0]);
for(const[v1,r1]of seen.slice(0,2)){if(performance.now()-T1>3500)break;let v=v1,r=r1;for(const s of[.08,.04,.02])for(let n=0;n<2;n++){let up=0;for(const[a,b,c,d]of[[-1,0,1,0],[1,0,-1,0],[0,0,1,0],[0,0,-1,0],[0,-1,0,1],[0,1,0,-1],[0,0,0,1],[0,0,0,-1]]){const z=[r[0]+a*s*r[2],r[1]+b*s*r[3],r[2]*(1+c*s),r[3]*(1+d*s)],y=await go(box(...z),z);if(y>v){v=y;r=z;up=1}}if(!up)break}}
return best[0]>v0+.02?best[1].map(p=>[Math.min(W,Math.max(0,p[0])),Math.min(H,Math.max(0,p[1]))]):null}
async function fdFind(){
FD.print='';const run=++FD.run,t0=performance.now();$('fdH').textContent='بندوّر…';$('fdNote').textContent='';
if(FD.auto){FD.auto=0;try{const q=await fdScan(await fdLoad(),run);if(run!==FD.run)return;if(q){FD.q=q;fdDraw()}}catch(e){if(run!==FD.run)return}}
const g=imFlat(FD.g,FD.q);let m=homog(UQ,FD.q);if(!m)return;
try{
const X=await fdLoad(),best=new Float32Array(X.N).fill(-1),tops=[];let t=performance.now();const tryF=f=>{const b=new Float32Array(X.N).fill(-1);fdScore(X,f,b);let v=-1;for(let i=0;i<X.N;i++){if(b[i]>v)v=b[i];if(b[i]>best[i])best[i]=b[i]}tops.push([v,f])};
const qk=[0,1,2,3].map(r=>{const h0=homog(UQ,fdTurn(FD.q,r));if(!h0)return -1;let top=-1;for(const[x,y,a,b]of[[0,0,1,1],[.03,.03,.94,.94],[-.03,0,1.06,1],[0,-.03,1,1.06],[.06,.03,.88,.94]]){const h=homog(UQ,[[x,y],[x+a,y],[x+a,y+b],[x,y+b]].map(p=>mapPt(h0,p[0],p[1])));if(!h)continue;const f=imFeat(imGrid(h,g.d,g.w,g.h)),z=new Float32Array(X.N).fill(-1);fdScore(X,f,z);fdScore(X,fdFlip(f),z);for(let i=0;i<X.N;i++)if(z[i]>top)top=z[i]}return top});
let br=0;for(let r=1;r<4;r++)if(qk[r]>qk[br]+(br?0:.01))br=r;await new Promise(r=>setTimeout(r));if(run!==FD.run)return;
for(const r of br?[br,0]:[0]){const m=homog(UQ,fdTurn(FD.q,r));for(const[x,y,a,b]of FREG){
const u=[[x,y],[x+a,y],[x+a,y+b],[x,y+b]].map(p=>mapPt(m,p[0],p[1])),h=homog(UQ,u);if(!h)continue;
const f=imFeat(imGrid(h,g.d,g.w,g.h));tryF(f);tryF(fdFlip(f));
if(performance.now()-t>40){await new Promise(r=>setTimeout(r));t=performance.now();if(run!==FD.run)return}
}}
if(run!==FD.run)return;m=homog(UQ,fdTurn(FD.q,br));FD.turn=br;
FD.print=lnPrint(X,imFeat(imGrid(m,g.d,g.w,g.h)));
const part=new Float32Array(X.N).fill(-1);tops.sort((a,b)=>b[0]-a[0]);for(const[,f0]of tops.slice(0,4))for(const[x0,y0,x1,y1]of FDM){const f=f0.slice();for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++)for(let q=0;q<8;q++){const j=(y*8+x)*8+q;f[j]=X.mu[j]}fdScore(X,f,part)}
for(let i=0;i<X.N;i++)if(part[i]-.03>best[i])best[i]=part[i]-.03;
if(X.off)for(let i=X.N0;i<X.N;i++)best[i]-=X.off[i];
if(X.neg&&X.neg.length){const pr=lnVec(FD.print),ps=new Map();for(const z of X.neg){let c=0;for(let k=0;k<X.K;k++)c+=pr[k]*z.v[k];if(c>.8)ps.set(z.n,Math.min(.15,(ps.get(z.n)||0)+.08))}for(let i=0;i<X.N0;i++){const w=ps.get(X.id[i]);if(w)best[i]-=w}}
const by=new Map();for(let i=0;i<X.N;i++){const n=X.id[i];if(D[n-1]&&!(by.get(n)>=best[i]))by.set(n,best[i])}
FD.res=[...by].sort((a,b)=>b[1]-a[1]).slice(0,24);FD.ms=performance.now()-t0;fdShow();
}catch(e){FD.err=e;if(run===FD.run){$('fdH').textContent='البحث ما اشتغلش';$('fdNote').textContent='اتأكد إن النت شغال، وحرّك أي نقطة عشان يجرّب تاني.'}}
}
function fdRect(cx,cy,w,h,a){const c=Math.cos(a),s=Math.sin(a);return[[-w/2,-h/2],[w/2,-h/2],[w/2,h/2],[-w/2,h/2]].map(([x,y])=>[cx+x*c-y*s,cy+x*s+y*c])}
function fdTight(P){ // the smallest box, at any angle, around the points
let B=null;for(let t=0;t<90;t++){const a=t*Math.PI/180,c=Math.cos(a),s=Math.sin(a);let x0=1e9,x1=-1e9,y0=1e9,y1=-1e9;for(const[x,y]of P){const u=x*c+y*s,v=-x*s+y*c;if(u<x0)x0=u;if(u>x1)x1=u;if(v<y0)y0=v;if(v>y1)y1=v}const A=(x1-x0)*(y1-y0);if(!t||A<B.A)B={A,t,x0,x1,y0,y1,A0:t?B.A0:A}}
if(B.A>B.A0*.93||B.t<4||B.t>86)return null;let a=B.t*Math.PI/180,w=B.x1-B.x0,h=B.y1-B.y0;const u=(B.x0+B.x1)/2,v=(B.y0+B.y1)/2,cx=u*Math.cos(a)-v*Math.sin(a),cy=u*Math.sin(a)+v*Math.cos(a);if(w>h){[w,h]=[h,w];a-=Math.PI/2}return fdRect(cx,cy,w,h,a)}
function fdLean(g){ // a busy background: how far the straight edges in the photo lean
const{d,w,h}=g,H=new Float64Array(90);for(let j=2;j<h-2;j+=2)for(let i=2;i<w-2;i+=2){const k=j*w+i,x=d[k+1]-d[k-1]+(d[k+1+w]-d[k-1+w]+d[k+1-w]-d[k-1-w])/2,y=d[k+w]-d[k-w]+(d[k+w+1]-d[k-w+1]+d[k+w-1]-d[k-w-1])/2,m=Math.hypot(x,y);if(m>.15)H[(Math.round(Math.atan2(y,x)*180/Math.PI)+360)%90]+=m}
const S=Array.from(H,(_,i)=>[-2,-1,0,1,2].reduce((q,o)=>q+H[(i+o+90)%90]*(3-Math.abs(o)),0));let b=0;S.forEach((v,i)=>{if(v>S[b])b=i});const z=Math.max(S[0],S[1],S[89],S[2],S[88]);
return b>4&&b<86&&S[b]>z*1.5?b*Math.PI/180:0}
function fdBoxOf(g){ // a design on a plain background: start on its own edges
const{d,w,h}=g,e=[];for(let i=0;i<w;i+=3)e.push(d[i],d[(h-1)*w+i]);for(let j=0;j<h;j+=3)e.push(d[j*w],d[j*w+w-1]);e.sort((a,b)=>a-b);
const md=e[e.length>>1],inn=[[w*.12,h*.1],[w*.88,h*.1],[w*.88,h*.9],[w*.12,h*.9]],busy=()=>{let a=fdLean(g);if(!a)return inn;let B=0;for(const t of[a,a-Math.PI/2]){const c=Math.abs(Math.cos(t)),s=Math.abs(Math.sin(t)),k=.92*Math.min(w/(.5*c+s),h/(.5*s+c));if(k>B){B=k;a=t}}return fdRect(w/2,h/2,B*.5,B,a)};if(e[Math.floor(e.length*.9)]-e[Math.floor(e.length*.1)]>.08)return busy();
const cx=new Uint32Array(w),cy=new Uint32Array(h);for(let j=0,k=0;j<h;j++)for(let i=0;i<w;i++,k++)if(Math.abs(d[k]-md)>.25){cx[i]++;cy[j]++}
const a=cx.findIndex(v=>v>h*.02),b=cx.findLastIndex(v=>v>h*.02),c=cy.findIndex(v=>v>w*.02),f=cy.findLastIndex(v=>v>w*.02);
if(a<0||c<0||(b-a)*(f-c)<w*h*.08)return inn;
const P=[];for(let j=c;j<=f;j+=2){let l=-1,r=-1,n=0;for(let i=a;i<=b;i++)if(Math.abs(d[j*w+i]-md)>.25){n++;if(l<0)l=i;r=i}if(n>2)P.push([l,j],[r+1,j])}
return(P.length>8&&fdTight(P))||[[a,c],[b+1,c],[b+1,f+1],[a,f+1]];
}

window.aemFind=async(im,designs)=>{D=designs;const k=Math.min(1,1000/Math.max(im.width,im.height)),c=document.createElement('canvas');c.width=Math.max(2,Math.round(im.width*k));c.height=Math.max(2,Math.round(im.height*k));
const x=c.getContext('2d',{willReadFrequently:true});x.fillStyle='#fff';x.fillRect(0,0,c.width,c.height);x.imageSmoothingQuality='high';x.drawImage(im,0,0,c.width,c.height);
const p=x.getImageData(0,0,c.width,c.height).data,d=new Float32Array(c.width*c.height);for(let i=0,j=0;i<d.length;i++,j+=4)d[i]=(p[j]*.299+p[j+1]*.587+p[j+2]*.114)/255;
FD.im=c;FD.g={d,w:c.width,h:c.height};FD.q=fdBoxOf(FD.g);FD.auto=1;FD.res=null;FD.err=null;await fdFind();if(!FD.res)throw FD.err||Error('find');return FD.res.map(r=>r[0])};
})();
