/* Offline Node.js 20+ arithmetic and control tests. Simulated browser elements. */
'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),vm=require('node:vm');
const html=fs.readFileSync(__dirname+'/Which-Order.html','utf8');
const ids=Array.from(html.matchAll(/\bid="([a-zA-Z0-9]+)"/g),m=>m[1]);
assert.equal(new Set(ids).size,ids.length);
const el=Object.fromEntries(ids.map(id=>[id,{value:'',style:{},textContent:'',className:'',
  addEventListener(key,f){this[key]=f},setAttribute(key,v){this[key]=v}}]));
const range=html.match(/<input [^>]*id="k"[^>]*>/)[0];
for(const value of ['min="0"','step="1"','max="36"'])assert(range.includes(value));
for(const [name,expected] of [['d',[[6,2,8],[2,0,2],[8,2,10]]],['f',[[7,1,8],[1,1,2],[8,2,10]]]]){
  const table=html.split('id="matrix'+name+'">')[1].split('</table>')[0];
  const values=Array.from(table.matchAll(/<tr><th scope="row">[^<]+<\/th>(.*?)<\/tr>/g),
    m=>Array.from(m[1].matchAll(/<td>(\d+)<\/td>/g),x=>Number(x[1])));
  assert.deepEqual(values,expected);
  const rows=values.slice(0,2).map((row,i)=>({cells:[i,...row].map(v=>({textContent:String(v)}))}));
  el['matrix'+name].tBodies=[{rows}];
}
const ctx={document:{getElementById(id){assert(Object.hasOwn(el,id));return el[id]}}};
vm.createContext(ctx);
vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx);
const text=id=>el[id].textContent;
const near=(a,b)=>assert(Math.abs(a-b)<1e-9,a+' vs '+b);
const read=str=>Number(str.replace('−','-'));
const divisor=str=>str.startsWith('√')?Math.sqrt(Number(str.slice(1))):Number(str);
function inspect(k){
  const norm=3969-3*k*k;
  assert(norm>0);assert.equal(Number(el.k.value),k);
  assert(text('ratio').startsWith(k+' / 63'));
  assert.equal(el.k['aria-valuetext'],k+' over 63');
  for(const [id,index] of [['neutral',0],['tie',35],['reverse',36]])assert.equal(el[id]['aria-pressed'],String(k===index));
  const endpoints=Array.from(text('weights').matchAll(/\((.*?)\)/g),m=>m[1].split(', ').map(Number));
  assert.equal(endpoints.length,2);
  const [end,start]=endpoints;
  for(const arr of endpoints)assert(arr.length===4&&arr.every(x=>Number.isInteger(x)&&x>=0));
  const w=end.map((x,i)=>x-start[i]),scale=(63+k)/w[1];
  assert(Number.isInteger(scale)&&scale>0);
  assert.deepEqual(w.map(v=>v*scale),[63-3*k,63+k,63+k,63+k]);
  assert(text('exact').includes('√'+norm+'.'));
  for(const [id,z,counts] of [['d',2,[6,2,2,0]],['f',6,[7,1,1,1]]]){
    const suffix=id.toUpperCase(),Q=100-36-36-z*z;
    let a=0,u=0,m=0,c=0;
    for(let i=0;i<4;i++){
      for(let j=0;j<4;j++){
        if(i===j)a+=counts[i]*counts[j];
        else u+=counts[i]*counts[j];
      }
      m+=counts[i]*end[i];c+=counts[i]*start[i];
    }
    assert.equal(Number(text('like'+id)),a);assert.equal(Number(text('unlike'+id)),u);
    assert.equal(text('xyz'+id),'6, 6, '+z);
    assert.equal(text('beta'+id),(25/a).toFixed(3));
    assert.equal(read(text('inv'+id).split(' = ')[1]),Q);
    assert.equal(2*(u-a),Q);
    assert.equal(Math.sign(Q),Math.sign(25/a-.5));
    const numerator=630-k*(12+z);
    const time=numerator/Math.sqrt(norm);
    assert.equal(Number(text('same'+suffix)),m);assert.equal(Number(text('cross'+suffix)),c);
    assert.equal(read(text('diff'+suffix)),m-c);
    assert.equal((m-c)*scale,numerator);
    near(divisor(text('div'+suffix))*scale,Math.sqrt(norm));
    assert(Math.abs(read(text('value'+id))-time)<.005001);
    assert.equal(text('order'+id),time===0?'Tied':time<0?'Earlier':'Later');
    const bar=el['bar'+id],left=parseFloat(bar.style.left),width=parseFloat(bar.style.width);
    assert(left>=0&&width>=0&&left+width<=100);
    near(left,20+5*Math.min(0,time));near(width,5*Math.abs(time));
    assert.equal(bar.className,'bar'+(time===0?' tie':time<0?' left':''));
    if(id==='d')assert(time>0);
    else assert.equal(Math.sign(time),Math.sign(35-k));
  }
  if(k===0){
    assert.equal(text('valued'),'+10');assert.equal(text('valuef'),'+10');
    assert.deepEqual(w,[7,7,7,7]);assert.equal(text('diffD'),'+70');assert.equal(text('diffF'),'+70');
  }
  if(k===35){assert.equal(text('valuef'),'0');assert.equal(text('sameF'),text('crossF'));assert(text('headline').includes('tie'))}
  if(k===36){
    assert.equal(text('valued'),'+14');assert.equal(text('valuef'),'−2');assert(text('headline').includes('reverses'));
    assert.deepEqual(end,[0,11,11,11]);assert.deepEqual(start,[5,0,0,0]);
    assert.deepEqual(['sameD','crossD','sameF','crossF'].map(x=>Number(text(x))),[44,30,33,35]);
  }
}
inspect(0);
for(let k=0;k<=36;k++){el.k.value=String(k);el.k.input();inspect(k)}
let shortcuts=0;
for(const [id,k] of [['neutral',0],['tie',35],['reverse',36]]){
  for(let j=0;j<=36;j++){
    el.k.value=String(j);el.k.input();
    el[id].click();inspect(k);shortcuts++;
  }
}
console.log('PASS. 37 slider settings, 74 signed readings, '+shortcuts+' shortcut transitions, both tables and endpoint agreement counts. Mock document only.');
