let nseq=0,ncases=0,pairs=0;
for(let m=0;m<=12;m++){
 const totals=Array(m+1).fill(0);
 for(let code=0;code<2**m;code++){
   const w=Array.from({length:m},(_,i)=>(code>>i)&1?'B':'A');
   const j=w.filter(x=>x==='B').length;
   const t=trajectory(w);assert.equal(t.b,20*4**m);assert.equal(t.c,2*m+j);
   t.steps.forEach(({type,path},i)=>assert.deepEqual(path,(type==='A'?[20,35,80]:[20,32,50,80]).map(v=>v*4**i)));
   totals[j]++;nseq++
 }
 data.m.value=m;data.m.change();
 data.allA.click();assert.equal(data.count.textContent,2*m);
 data.allB.click();assert.equal(data.count.textContent,3*m);
 data.mix.click();assert.equal(data.count.textContent,2*m+Math.floor(m/2));
 for(let i=0;i<m;i++){
   let last=data.count.textContent;data.blocks.click({target:{dataset:{i:String(i)}}});assert.equal(Math.abs(last-data.count.textContent),1);
 }
 for(let j=0;j<=m;j++){
  assert.equal(totals[j],choose(m,j));
  data.groups.click({target:{closest(){return {dataset:{j:String(j)}}}}});
  assert.equal(data.count.textContent,2*m+j);
  for(let k=1;k<=13;k++){
    data.k.value=k;data.k.change();assert.equal(data.note.className,k<=m?'note warn':'note');ncases++;
  }
  for(let z=0;z<=m;z++){
    assert.equal(2*m+z+3*m-j===5*m,j===z);pairs++
  }
 }
 data.enough.click();assert.equal(data.note.className,'note');
 data.less.click();assert.equal(data.note.className,m?'note warn':'note')
}
console.log(nseq,ncases,pairs);data.m.value=3;data.m.change();data.mix.click();data.k.value=2;data.k.change();
console.log(data.target.textContent,data.witness.textContent)
