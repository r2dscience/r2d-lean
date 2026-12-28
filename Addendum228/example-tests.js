let entries=[];
for(let size=2;size<=10;size++){
 data.n.value=String(size);data.n.change();assert.equal(all[0].R[0],BigInt(size*size));
 const count=all.filter(v=>v.kind==='whole').length;
 console.log(size,count,all.length);
 for(const z of all){
  const {counts,D,R,kind,mask}=z;
  assert(counts.every(q=>q[1]===1n));
  assert(counts.map(q=>q[0]).reduce(gcd)===1n);
  entries.push([size,mask,String(D),show(R),kind,counts.map(show)])
 }
}
for(const v of ['four','fail','five','three']){
 data[v].click();console.log(v,data.product.textContent,data.initial.textContent,data.trace.textContent,data.result.textContent,data.reason.textContent)
}
data.four.click();
data.rows.click({target:{dataset:{i:'1',rev:'1'}}});assert.equal(mask,1);assert.equal(data.result.textContent,'Impossible');
data.rows.click({target:{dataset:{i:'1',rev:'0'}}});assert.equal(mask,0);assert.equal(data.result.textContent,'Possible');
data.five.click();assert.equal(data.trace.textContent,'5 → 2 → 4 → 8 → 20');
for(const k of ['all','floor','whole','down']){data.filter.value=k;data.filter.change();assert(data.list.innerHTML.length>0)}
data.list.click({target:{dataset:{mask:'0'}}});assert.equal(mask,0);
console.log('Checked',entries.length,'assignments')
