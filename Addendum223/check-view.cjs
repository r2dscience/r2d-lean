/* Run the self-contained script with mock elements. Requires Node.js 20+. */
const assert=require('node:assert/strict'),fs=require('node:fs'),vm=require('node:vm');
const html=fs.readFileSync(__dirname+'/Duration-Lab.html','utf8');
let width=650;
const mock=()=>({value:'0',innerHTML:'',viewBox:{baseVal:{}},
  setAttribute(k,v){this[k+'Attribute']=v;if(k==='viewBox')this.viewBox.baseVal.width=Number(v.split(' ')[2])},
  addEventListener(k,f){this[k]=f},getBoundingClientRect(){return {left:20,width}},
  setPointerCapture(id){this.id=id},hasPointerCapture(id){return this.id===id}});
const elements=Object.fromEntries(Array.from(html.matchAll(/\bid="([A-Za-z0-9]+)"/g),m=>[m[1],mock()]));
const buttons=Array.from(html.matchAll(/data-t="(-?\d+)"/g),m=>({...mock(),dataset:{t:m[1]}}));
const levels=Array.from(html.matchAll(/name="k" value="(\d+)"/g),m=>({...mock(),value:m[1],checked:m[1]==='2'}));
const ctx={document:{getElementById(id){assert(elements[id]);return elements[id]},
  querySelectorAll(k){return k==='button[data-t]'?buttons:levels}},window:mock()};
vm.createContext(ctx);
vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx);
const near=(a,b)=>assert(Math.abs(a-b)<1e-9,a+' versus '+b);
const {g,reference}=elements;
let seen=0;
for(const level of levels) {
  const k=Number(level.value);
  for(const l of levels)l.checked=l===level;
  width=[340,380,562,710][k-2];
  level.change();ctx.window.resize();
  for(const b of buttons){b.click();assert.equal(reference.value,b.dataset.t);assert.equal(b['aria-pressedAttribute'],'true')}
  g.pointerdown({pointerId:9,clientX:56});assert.equal(reference.value,'-150');
  g.pointermove({pointerId:9,clientX:width});assert.equal(reference.value,'150');
  for(let i=-150;i<=150;i++){
    const t=i/100;
    reference.value=String(i);reference.input();
    const {A,B,r}=ctx.profile(k,t),a=A.totals,b=B.totals;
    near(r,k**t);near(a.D,k*k+1);near(b.D,2*k);
    for(const key of ['p','q','T','X'])near(a[key],b[key]);
    near(a.T,(k*k+1)*(r+1/r)/2);near(a.X,(k*k+1)*(r-1/r)/2);
    for(const z of [...A.parts,...B.parts]){
      near(z.D*z.D,z.T*z.T-z.X*z.X);near(z.K,z.T-Math.abs(z.X));
    }
    near(a.K,ctx.ordinate(k,t,false));near(b.K,ctx.ordinate(k,t,true));
    assert.equal(a.K-b.K>1e-10,Math.abs(i)<100);
    assert(g.innerHTML.includes('<polygon')&&!/NaN|undefined|Infinity/.test(g.innerHTML));
    assert.equal(elements.answer.textContent,'= '+(k-1)**2);
    seen++;
  }
  const n=120000;
  let area=0;
  for(let j=0;j<n;j++){
    const t=-1+(j+.5)*2/n;
    area+=ctx.ordinate(k,t,false)-ctx.ordinate(k,t,true);
  }
  near(area*Math.log(k)/n,(k-1)**2);
}
assert.equal(seen,1204);
console.log('PASS. '+seen+' slider states, knot and pointer interactions, four numerical integrals. Mock document only.');
