/* Numerical and interaction checks using a mock document. Requires Node.js. */
const assert=require('node:assert/strict'),fs=require('node:fs'),vm=require('node:vm');
const html=fs.readFileSync(__dirname+'/Depth-Lab.html','utf8');
const buttons=(key,values)=>values.map(v=>({dataset:{[key]:String(v)},setAttribute(k,w){this[k]=w;}}));
const times=buttons('t',[0,25,50,75,100]),ns=buttons('n',[2,3,4]);
const el=Object.fromEntries(Array.from(html.matchAll(/\bid="([a-zA-Z]+)"/g),m=>[m[1],{innerHTML:'',value:'0',checked:false}]));
const ctx={document:{getElementById(k){assert(el[k]);return el[k];},
 querySelectorAll(sel){return sel==='[data-t]'?times:ns;}}};
vm.createContext(ctx);
vm.runInContext(html.split('<script>')[1].split('</script>')[0]+';this.examples=cases;',ctx);
let total=0;
for(const button of ns){
 button.onclick();
 const n=Number(button.dataset.n),c=ctx.examples[n],extra=[0,0,-1,25,50][n];
 for(const b of times){b.onclick();assert.equal(el.station.value,b.dataset.t);}
 for(const reveal of [false,true]){
  el.reveal.checked=reveal;el.reveal.onchange();
  for(let t=0;t<=100;t++){
   el.station.value=String(t);
   el.station.oninput();
   const d=ctx.compare(t,n),same=t===0||t===100||t===extra;
   assert.equal(d.same,same);
   assert.equal(el.head.textContent.includes('agree here'),same);
   assert.equal(el.sa.innerHTML.includes('Hidden'),!reveal);
   for(let k of ['a','b']){
     const expected=Array.from(c[k],([L,R])=>L*100-t*(L-R)).sort((a,b)=>a-b);
     assert.deepEqual(Array.from(d[k]),expected);
     assert(!el[k].innerHTML.includes('NaN'));
     assert.equal((el[k].innerHTML.match(/opacity/g)||[]).length,reveal?n:0);
   }
   const m=(list,k)=>list.reduce((s,x)=>s+x**k,0);
   assert.equal(m(d.a,1),m(d.b,1));
   assert.equal(m(d.a,2)===m(d.b,2),n!==2||same);
   assert.equal(m(d.a,c.power)===m(d.b,c.power),same);
   if(n===4)assert.equal(m(d.b,3)-m(d.a,3),0+72*t*(t-50)*(t-100));
   total++;
  }
 }
}
console.log(total+' changes of viewpoint and match visibility passed. This uses a simulated document, without browser layout.');
