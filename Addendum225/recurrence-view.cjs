/* Node.js 20+ arithmetic and interaction tests with simulated browser elements. */
'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),vm=require('node:vm');
const html=fs.readFileSync(__dirname+'/Recurrence-Lab.html','utf8');
const mock=()=>({value:'',max:'',style:{},checked:false,disabled:false,className:'',
  innerHTML:'',textContent:'',addEventListener(k,f){this[k]=f},setAttribute(k,v){this[k]=v}});
const el=Object.fromEntries(Array.from(html.matchAll(/\bid="([a-zA-Z0-9]+)"/g),m=>[m[1],mock()]));
const ctx={document:{getElementById(id){assert(Object.hasOwn(el,id));return el[id]}}};
vm.createContext(ctx);
vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx);
const options=id=>Array.from(el[id].innerHTML.matchAll(/<option value="(\d+)"/g),m=>Number(m[1]));
const change=(id,n)=>{el[id].value=String(n);el[id].change()};
const initial=()=>{
  assert.deepEqual(['b','k','i','j','extra'].map(id=>Number(el[id].value)),[3,2,2,5,0]);
  assert.equal(el.restrict.checked,false);
  assert.equal(el.finish.textContent,'Add 4 to both');
  assert.equal(el.top1.textContent,'No · 0');assert.equal(el.top2.textContent,'No · 0');
};
initial();
el.finish.click();assert.equal(el.second.textContent,'5 + 4 = 9');assert.equal(el.first.textContent,'2 + 4 = 6');
el.back.click();initial();
const near=(a,b)=>assert(Math.abs(a-b)<1e-10);
let pairs=0,settings=0,startsChecked=0,restrictedPairs=0,atEnd=0,schedules=0;
for(let b=2;b<=4;b++)for(let k=1;k<=3;k++)for(const restrict of [false,true]){
  el.restrict.checked=restrict;el.restrict.change();
  change('b',b);change('k',k);
  const B=b**k;
  const all=Array.from({length:B+1},(_,t)=>t);
  const subset=all.filter(t=>t===B||/^[01]+$/.test(t.toString(b)));
  assert.equal(subset.length,2**k+1);
  assert.equal((el.cuts.innerHTML.match(/<span/g)||[]).length,B+1);
  assert.equal((el.cuts.innerHTML.match(/"chosen"/g)||[]).length,2**k);
  assert(el.list.innerHTML.includes(subset.join(', ')));
  const M=subset.at(-2);
  assert.equal(el.lastNo.textContent,String(M));
  assert.equal(el.fewStates.textContent,'M + 2 = '+(M+2));
  assert.equal(el.finalOffset.textContent,String(B-1));
  assert.equal(el.allStates.textContent,'B + 1 = '+(B+1));
  assert(el.stable.textContent.includes('M + 1 = '+(M+1)+'.'));
  assert.equal(el.stable.textContent.includes('coincides'),b===2);
  if(!restrict)for(const offsets of [[0],subset.slice(0,-1),all.slice(0,-1)]){
    const last=offsets.at(-1);
    // Saturation at last + 1 answers every permitted query from then on.
    for(const group of [0,1,2,3])for(const offset of offsets){
      const n=group*B+offset;
      assert.equal(Math.min(n,last+1)===last+1,n>=B);
    }
    // Every shorter deterministic record has a transient t and period d
    // with t+d <= last+1. At last+d*B, it repeats the old answer.
    for(let t=0;t<=last;t++)for(let d=1;d<=last+1-t;d++){
      const state=n=>n<t?n:t+(n-t)%d;
      assert.equal(state(last),state(last+d*B));
      assert(last<B&&last+d*B>=B);
    }
    schedules++;
  }
  const allowed=restrict?subset:all;
  assert.deepEqual(options('i'),allowed.slice(0,-1));
  assert.deepEqual(options('j'),allowed.slice(1));
  for(const id of ['i','j'])for(const n of options(id)){
    change(id,n);
    assert.equal(Number(el[id].value),n);
    assert(Number(el.i.value)<Number(el.j.value));
    assert(allowed.includes(Number(el.i.value))&&allowed.includes(Number(el.j.value)));
    startsChecked++;
  }
  for(const i of allowed)for(const j of allowed){
    if(i>=j)continue;
    change('i',i);change('j',j);
    assert.equal(Number(el.i.value),i);assert.equal(Number(el.j.value),j);
    assert.equal(Number(el.extra.max),B-j);assert.equal(el.extra.disabled,j===B);
    assert.equal(Number(el.extra.value),0);
    if(j===B)atEnd++;
    for(let t=0;t<=B-j;t++){
      el.extra.value=String(t);el.extra.input();
      assert.equal(el.first.textContent,i+' + '+t+' = '+(i+t));
      assert.equal(el.second.textContent,j+' + '+t+' = '+(j+t));
      assert.equal(el.number.textContent,t+' / '+(B-j));
      assert.equal(el.top1.textContent,'No · 0');
      assert.equal(el.top2.textContent,j+t===B?'Yes · 1':'No · 0');
      assert.equal(el.finish.disabled,j+t===B);assert.equal(el.back.disabled,t===0);
      assert.equal(el.title.textContent.includes('different'),j+t===B);
      for(const [h,start] of [[1,i],[2,j]]){
        near(parseFloat(el['base'+h].style.width),100*start/B);
        near(parseFloat(el['added'+h].style.width),100*t/B);
      }
      settings++;
    }
    if(j<B){
      el.back.click();assert.equal(el.extra.value,'0');
      el.finish.click();assert.equal(el.extra.value,String(B-j));
      assert.equal(el.top2.textContent,'Yes · 1');assert.equal(el.top1.textContent,'No · 0');
    }
    pairs++;
    if(restrict)restrictedPairs++;
  }
}
el.defaults.click();initial();
assert.equal(schedules,27);
console.log('PASS. '+schedules+' reporting schedules, saturating counters and all shorter transient and period pairs.');
console.log('PASS. '+pairs+' starting pairs across both modes ('+restrictedPairs+' in restricted mode), '+settings+' continuations, '+atEnd+' cases starting at the endpoint and '+startsChecked+' selector choices. Mock document only.');
