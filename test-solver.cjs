const assert=require("node:assert/strict");
const K=["mirai","makoto","roco","arisa","zero","music","awake","drink","cx","event","other"];const C=[0,1,2,3,4,5];const N=["未来","真","ロコ","亜利沙","0コスト音楽","その他音楽","赤覚醒","スパドリ","扉","CXサーチ","その他手札"];const MODE={"":"no","M":"yes","B":"burn","MB":"mb","BM":"bm","BB":"bb"};
function solve(input,limit=16000){
 const hv=K.map(k=>input.parts.h[k]||0),wv=K.map(k=>input.parts.w[k]||0);
 const total=x=>x.reduce((a,b)=>a+b,0);
 const errors=[];
 if(total(hv)>input.hand)errors.push('手札内訳が総枚数を超えています');
 if(input.arisa+input.support>5)errors.push('舞台が5面を超えています');
 for(let i=0;i<11;i++)if(i!==4&&i!==5&&i!==10&&hv[i]+wv[i]+(i===3?input.arisa:0)>4)errors.push(N[i]+'が4枚を超えています');
 if(errors.length)return {errors,found:{},near:{},visited:0,truncated:false};
 hv[10]+=input.hand-total(hv);
 const knownCX=input.deckDoor||0;
 if(!Number.isInteger(knownCX)||knownCX<0||knownCX>4||knownCX+hv[8]+wv[8]>4||(input.deck>0&&knownCX>input.deck))return {errors:['山札の扉枚数を確認してください'],found:{},near:{},visited:0,truncated:false};
 const initial={h:hv,w:wv,b:[...Array(input.arisa).fill(6),...Array(input.support).fill(10)].sort((a,b)=>a-b),s:Array(input.stock).fill(-1),c:input.clock,ac:0,f:0,r:'',draw:0,doorLeft:knownCX,parent:null,step:'開始',depth:0};
 const clone=x=>({...x,h:x.h.slice(),w:x.w.slice(),b:x.b.slice(),s:x.s.slice(),parent:x,depth:x.depth+1});
 const key=x=>[x.h.join(','),x.w.join(','),x.b.join(','),x.s.join(','),x.c,x.ac,x.f,x.r,x.draw,x.doorLeft].join('|');
 const fmt=c=>Math.floor(c/7)+'-'+c%7;
 const stand=x=>x.b.filter(v=>v===0).length;
 const found={},near={},seen=new Set(),stack=[initial];let visited=0,cut=false;
 function pay(x,n){for(let i=0;i<n;i++){const k=x.s.pop();if(k>=0)x.w[k]++;}}
 function push(x,step,out){x.b.sort((a,b)=>a-b);x.step=step;out.push(x);}
 function useDeck(x,n){if(input.deck>0&&x.draw+n>=input.deck)return false;x.draw+=n;x.doorLeft=Math.max(0,x.doorLeft-n);return true;}
 function path(x,finish=false){let arr=[];for(let q=x;q;q=q.parent)arr.push({step:q.step,stock:q.s.length,hand:total(q.h),clock:fmt(q.c),stage:q.b.map(v=>N[v>>1]+(v%2?'(レスト)':''))});arr.reverse();if(finish){arr.push({step:'赤覚醒使用（手札3枚捨て）',stock:x.s.length-7,hand:total(x.h)-4,clock:fmt(x.c)});arr.push({step:'扉を貼り未来3面アタック',stock:x.s.length-7,hand:total(x.h)-5,clock:fmt(x.c)});}return arr;}
 function gap(x){const g=[];if(x.c<21)g.push([21-x.c,'レベル3まであと'+(21-x.c)]);if(!input.red)g.push([1,'赤発生']);if(stand(x)<3)g.push([3-stand(x),'立っている未来＋'+(3-stand(x))]);if(!x.h[6])g.push([1,'赤覚醒']);if(!x.h[8])g.push([1,'扉']);if(x.s.length<7)g.push([7-x.s.length,'ストック＋'+(7-x.s.length)]);let hg=Math.max(0,5-total(x.h)-(x.h[6]?0:1)-(x.h[8]?0:1));if(hg)g.push([hg,'余剰手札＋'+hg]);return g;}
 function recover(x,out,desc){
  const choices=[[]];
  for(const i of C)if(x.w[i]){choices.push([i]);for(const j of C)if(j>=i&&x.w[j]>(i===j?1:0))choices.push([i,j]);}
  for(const a of choices){const y=clone(x);y.parent=x.parent;y.depth=x.depth;for(const i of a){y.w[i]--;y.h[i]++;}push(y,desc+(a.length?'：'+a.map(i=>N[i]).join('・')+'回収':'：回収なし'),out);}
 }
 function makoto(x,out,desc){
  const choices=[-1,...(x.b.length===5?C.filter(k=>x.w[k]):[])];
  for(const k of choices){
   const y=clone(x);y.parent=x.parent;y.depth=x.depth;if(k>=0){y.w[k]--;y.s.push(k);}
   const prefix=desc+(k>=0?'／'+N[k]+'をストブ':'');
   push(y,prefix,out);
   for(const v of new Set(y.b)){
    // One Makoto is the source; another copy, if present, can be sacrificed.
    if((v>>1)===1&&y.b.filter(q=>(q>>1)===1).length===1)continue;
    // Preserving standing Mirai is optimal unless an extra fourth copy exists.
    if(v===0&&stand(y)<=3)continue;
    for(const e of [6,7,9])if(y.w[e])for(const to of ['hand','stock']){
     const z=clone(y);z.parent=x.parent;z.depth=x.depth;z.b.splice(z.b.indexOf(v),1);z.w[v>>1]++;z.w[e]--;if(to==='hand')z.h[e]++;else z.s.push(e);
     push(z,prefix+'／'+N[v>>1]+'を控え室へ、'+N[e]+(to==='hand'?'回収':'ストック化'),out);
    }
   }
  }
 }
 function place(x,k,free,out){
  const level=k===3?2:k===4?0:3,cost=k===3?1:k===4?0:2;
  if(!x.h[k]||Math.floor(x.c/7)<level||(!free&&(x.s.length<cost||(k===2?!input.blue:k!==4&&!input.red))))return;
  if(k===0&&stand(x)>=3)return;
  if(k===2&&x.r.length>=2)return;
  // The input identifies zero-cost music but not its colour; no colour needed at level zero.
  const victims=x.b.length<5?[-1,...new Set(x.b.filter(v=>v!==0))]:[...new Set(x.b.filter(v=>v!==0))];
  for(const v of victims){
   const y=clone(x);if(!free)pay(y,cost);y.h[k]--;y.f=0;
   if(v>=0){y.b.splice(y.b.indexOf(v),1);y.w[v>>1]++;}
   y.b.push(k*2);
   const desc=N[k]+(free?'を未来で踏み倒し':'を登場'+(cost?'（'+cost+'ストック）':''))+(v>=0?'／'+N[v>>1]+'を上書き':'');
   if(k===0){y.f=1;push(y,desc,out);}
   else if(k===1)makoto(y,out,desc);
   else if(k===2){for(const e of ['M','B']){const z=clone(y);z.parent=x;z.depth=x.depth+1;z.r+=e;if(!(z.r in MODE))continue;if(e==='B'&&!useDeck(z,4))continue;push(z,desc+(e==='M'?'／魔石':'／4落下バーン（0～4点）'),out);}}
   else push(y,desc,out);
  }
 }
 while(stack.length){
  if(visited>=limit){cut=true;break;}
  const x=stack.pop(),id=key(x);if(seen.has(id))continue;seen.add(id);visited++;
  if(x.depth>26){cut=true;continue;}
  const mode=MODE[x.r];
  if(!x.f){
   const g=gap(x),score=g.reduce((n,v)=>n+v[0],0);
   if(!near[mode]||score<near[mode].score){near[mode]={score,gaps:g.map(v=>v[1]),state:x};}
   if(!g.length&&!found[mode]){found[mode]={state:x,steps:path(x,true)};if(Object.keys(found).length===6)break;}
  }
  const out=[];
  if(x.f){
   const y=clone(x);y.f=0;push(y,'未来の踏み倒しを使わない',out);
   for(const k of [4,3,1,2,0])place(x,k,true,out);
  }else{
   if(x.h[9]&&x.s.length>=1&&x.b.length>0&&x.c>=7&&x.doorLeft>0&&(input.deck===0||x.draw+1<input.deck||input.deck===undefined)){
    const y=clone(x);pay(y,1);y.h[9]--;y.w[9]++;y.h[8]++;y.doorLeft--;y.draw++;push(y,'CXサーチ（1ストック・色無視）：扉を山札から回収',out);
   }
   if(x.h[7]&&input.red&&x.c>=7){
    for(const v of new Set(x.b.filter(v=>v%2===0&&v!==0))){const y=clone(x);if(!useDeck(y,2))continue;y.h[7]--;y.w[7]++;y.s.push(-1,-1);y.b[y.b.indexOf(v)]=v+1;push(y,'スパドリ：'+N[v>>1]+'をレスト、2ストブ',out);}
   }
   for(const v of new Set(x.b.filter(v=>(v>>1)===3))){
    if(x.c>=27)continue;
    const y=clone(x);y.b.splice(y.b.indexOf(v),1);y.c++;y.ac++;
    let desc='亜利沙をクロックへ';
    if(y.c===21){y.w[3]+=y.ac;y.ac=0;desc+='（レベルアップ・別のカードをレベル置場へ）';}
    recover(y,out,desc);
   }
   for(const k of [4,3,1,2,0])place(x,k,false,out);
  }
  // Explore goal-directed states first, but retain other branches up to the explicit cap.
  const priority=y=>stand(y)*10+y.s.length*2+Math.min(total(y.h),10)+(y.c>=21?15:0)+(y.h[6]?5:0)+(y.h[8]?5:0)+y.r.length*3-y.depth+(y.f?3:0);
  out.sort((a,b)=>priority(a)-priority(b));for(const y of out)if(!seen.has(key(y)))stack.push(y);
 }
 const result={};for(const [m,v] of Object.entries(found))result[m]={steps:v.steps,stock:v.state.s.length-7,hand:total(v.state.h)-5};
 const closest={};for(const [m,v] of Object.entries(near))closest[m]={score:v.score,gaps:v.gaps,steps:path(v.state)};
 return {errors:[],found:result,near:closest,visited,truncated:cut};
}

const base={"stock":9,"hand":8,"arisa":0,"support":1,"clock":21,"red":1,"blue":0,"deck":0,"parts":{"h":{"mirai":3,"awake":1,"cx":1},"w":{}}};
const four={"stock":4,"hand":10,"arisa":0,"support":1,"clock":21,"red":1,"blue":0,"deck":0,"parts":{"h":{"mirai":3,"makoto":1,"drink":1,"awake":1,"cx":1},"w":{"music":1}}};
const inhand={"stock":10,"hand":7,"arisa":0,"support":1,"clock":20,"red":1,"blue":0,"deck":0,"parts":{"h":{"mirai":2,"arisa":1,"awake":1,"cx":1},"w":{"mirai":1,"music":1}}};
const chain={"stock":10,"hand":6,"arisa":1,"support":1,"clock":19,"red":1,"blue":0,"deck":0,"parts":{"h":{"mirai":1,"awake":1,"cx":1},"w":{"arisa":1,"mirai":2,"music":1}}};
const two={"stock":11,"hand":10,"arisa":0,"support":1,"clock":21,"red":1,"blue":1,"deck":0,"parts":{"h":{"mirai":3,"roco":2,"awake":1,"cx":1},"w":{}}};
assert.ok(solve(base).found.no);assert.ok(solve(four).found.no);assert.ok(solve(inhand).found.no);assert.ok(solve(chain).found.no);assert.ok(solve(two).found.bb);assert.ok(solve(two).found.mb);assert.ok(solve(two).found.bm);assert.equal(Object.keys(solve({...base,red:0}).found).length,0);assert.ok(solve({...base,hand:2}).errors.length);assert.ok(!solve({...four,deck:2}).found.no);console.log("10 solver tests passed");

const cxCase={...base,stock:10,hand:8,deck:20,deckDoor:1,parts:{h:{mirai:3,awake:1,event:1},w:{}}};
assert.ok(solve(cxCase).found.no,'CX search from hand');
assert.ok(solve(cxCase).found.no.steps.some(x=>x.step.includes('CXサーチ')));
assert.ok(!solve({...cxCase,deckDoor:0}).found.no,'unknown door not credited');
assert.ok(!solve({...cxCase,stock:9}).found.no,'search costs one');
assert.ok(!solve({...cxCase,deck:1}).found.no,'refresh excluded');
const cxMakoto={...base,stock:9,hand:9,deck:20,deckDoor:1,parts:{h:{mirai:3,awake:1,makoto:1},w:{event:1,music:1}}};
assert.ok(solve(cxMakoto).found.no,'Makoto recovers search');
assert.ok(solve(cxMakoto).found.no.steps.some(x=>x.step.includes('CXサーチ回収')));
console.log('CX search tests passed');
