/* Optional validation for the standalone illustration. Run with node check-view.cjs. */
const assert = require('node:assert/strict');
const vm = require('node:vm');
const fs = require('node:fs');
const html=fs.readFileSync(__dirname+'/Which-Answer.html','utf8');
const blocks={}, values={m:64,K:2};
function mock(id) {
  if(!blocks[id]) blocks[id]={handlers:{},children:[],addEventListener(e,f){this.handlers[e]=f;},
    setAttribute(key,v){this[key]=v;},getBoundingClientRect(){return {width:420,height:405,left:0,top:0};}};
  return blocks[id];
}
const document={getElementById:mock,querySelector(q){return {value:values[q.split('"')[1]]};}};
const ctx={document};
vm.createContext(ctx);
vm.runInContext(html.split('<script>')[1].split('</script>')[0]+'\nthis.result=()=>state;this.currentPair=()=>current;this.choiceZ=()=>choice;',ctx);
assert.equal(mock('area').textContent,'137');
assert.equal(mock('full').textContent,'627');
assert.equal(ctx.choiceZ(),4);
mock('plot').handlers.keydown({key:'ArrowLeft',preventDefault(){}});
assert.equal(ctx.currentPair().x,-1);
mock('hold').handlers.click();
mock('plot').handlers.pointermove({clientX:218,clientY:191,pointerType:'mouse'});
assert.equal(ctx.currentPair().x,0);
function binomial(n,r) {
  let v=1n;
  for(let i=1;i<=r;i++) v=(v*BigInt(n+1-i))/BigInt(i);
  return v;
}
let total=0;
for(const m of [3,8,16,64,256]){
 const L=Math.ceil(Math.sqrt(2*m*Math.log(8)))+2;
 const w=Array.from({length:Math.min(m,L)+1},(_,i)=>binomial(2*m,m-i));
 const peak=w[0]**4n;
 const expected=new Map([2,3,4,8].map(K=>[K,new Set()]));
 for(let x=-L;x<=L;x++)for(let y=-L;y<=L;y++)for(let z=-L;z<=L;z++) {
   if((x+y+z)%2!==0)continue;
   const h=[x+y+z,x-y-z,y-x-z,z-x-y].map(n=>Math.abs(n/2));
   if(Math.max(...h)>=w.length)continue;
   const score=h.reduce((a,k)=>a*w[k],1n);
   for (const [K,S] of expected) if (BigInt(K)*score>=peak) S.add([x,y,z].join(','));
 }
 for (const [K,S] of expected) {
   Object.assign(values,{m,K}); ctx.refresh();
   const state=ctx.result();
   assert.equal(S.size,state.F);
   for (const p of state.pairs.values()) {
     ctx.choosePoint(p,0);
     for (const [i,{z}] of p.zs.entries()) {
       ctx.setZ(i);
       assert(S.delete([p.x,p.y,z].join(',')));
       const cells=Array.from(mock('tables').innerHTML.matchAll(/<td[^>]*>(\d+)<small>/g),m=>Number(m[1]));
       assert.equal(cells.length,8);
       for(let j=0;j<4;j++)assert.equal(cells[j]+cells[j+4],2*m);
       assert.deepEqual([1,2,3].map(j=>cells[0]+cells[j]-2*m),[p.x,p.y,z]);
       total++;
     }
   }
   assert.equal(S.size,0);
 }
}
assert.equal(total,62576);
console.log('20 exact catalogues and '+total+' triples passed. The test uses a mocked DOM and checks no browser layout.');
