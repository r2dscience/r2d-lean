/* Offline arithmetic and controls check. Run node calibration-view.cjs beside the HTML. */
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const vm=require('node:vm');
const html=fs.readFileSync(__dirname+'/Calibration-Lab.html','utf8');
const mock=()=>({value:'',innerHTML:'',textContent:'',className:'',
  addEventListener(name,f){this[name]=f},setAttribute(name,value){this[name]=value}});
const nodes=Object.fromEntries(Array.from(html.matchAll(/\bid="([A-Za-z0-9]+)"/g),m=>[m[1],mock()]));
const ctx={document:{getElementById(id){assert(Object.hasOwn(nodes,id));return nodes[id]}}};
vm.createContext(ctx);
vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx);
const options=id=>Array.from(nodes[id].innerHTML.matchAll(/<option value="([^"]+)"/g),m=>m[1]);
const fields=['ni','nj','A','B'];
const values=fields.map(options);
const readPairs=()=>[0,1,2,3].map(index=>{
  const source=nodes['step'+index].innerHTML;
  assert(!/NaN|Infinity|undefined/.test(source));
  const [,u,v]=source.match(/class="values">\((\d+), (\d+)\)/);
  const bars=Array.from(source.matchAll(/width:([0-9.]+)%/g),m=>Number(m[1]));
  assert.equal(bars.length,2);
  assert(bars.every(n=>n>0&&n<=100));
  return [+u,+v];
});
const parse=s=>{const [x,y=1]=s.split('/').map(Number);return [x,y]};
function checkRatio(id,num,den){
  const [n,d]=parse(nodes[id].textContent);
  assert.equal(n*den,num*d);
  assert(n>=1&&d>=1&&Number.isInteger(n)&&Number.isInteger(d));
  for(let i=2;i<=Math.min(n,d);i++)assert(n%i||d%i);
  return [n,d];
}
assert.deepEqual(readPairs(),[[2,2],[4,1],[1,4],[2,2]]);
const expected=[
  [[2,2],[4,1],[1,4],[2,2]],
  [[3,3],[6,2],[2,6],[4,4]],
  [[9,9],[12,3],[3,12],[4,4]]
];
for(let k=0;k<expected.length;k++){
  nodes['case'+k].click();
  fields.forEach((id,s)=>assert(values[s].includes(nodes[id].value)));
  assert.deepEqual(readPairs(),expected[k]);
  assert.equal(nodes['case'+k]['aria-pressed'],'true');
  assert.equal(nodes.result.className==='outcome',k===0);
  const explanations=new Set();
  for(let t=0;t<4;t++){
    nodes['step'+t].click();
    for(let s=0;s<4;s++)assert.equal(nodes['step'+s]['aria-pressed'],String(t===s));
    explanations.add(nodes.why.textContent);
  }
  assert.equal(explanations.size,4);
}
let checked=0,closed=0;
for(const ni of values[0])for(const nj of values[1])for(const A of values[2])for(const B of values[3]){
  const i=Number(ni),j=Number(nj),[x,y]=parse(A),[u,v]=parse(B);
  [ni,nj,A,B].forEach((val,n)=>nodes[fields[n]].value=val);
  nodes[fields[checked%4]].change();
  checkRatio('c',j,i);
  checkRatio('ab',x*u,y*v);
  const [a,b]=checkRatio('alpha',x*i,y*j),[d,e]=checkRatio('beta',u*i,v*j);
  checkRatio('gain',x*u*i*i,y*v*j*j);
  const pairs=readPairs();
  assert.deepEqual(pairs[0],[b*e,b*e]);
  assert.deepEqual(pairs[2],pairs[1].slice().reverse());
  for(const t of [0,2]){
    assert.equal(pairs[t][0]*x*i,pairs[t+1][0]*y*j);
    assert.equal(pairs[t][1]*u*i,pairs[t+1][1]*v*j);
  }
  const pass=x*u*i*i===y*v*j*j;
  assert(nodes.rows.textContent.includes(a+'/'+b+(pass?' = ':' ≠ ')+e+'/'+d));
  assert.equal(pairs[3][0],pairs[3][1]);
  assert.equal(pairs[3][0]===pairs[0][0],pass);
  assert.equal(nodes.result.className==='outcome',pass);
  assert.equal(nodes.identity.textContent.includes('≠'),!pass);
  checked++;
  if(pass)closed++;
}
assert.equal(checked,4356);
console.log('PASS. '+checked+' exact input combinations. '+closed+' close. Three presets and four step controls verified in a mock document.');
