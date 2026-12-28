let cases=0;
for(const modeTest of ['UU','VU','UV','VV','Link']){
 if(modeTest==='Link')data.link.click();else{data['a'+modeTest[0]].click();data['c'+modeTest[1]].click()}
 let {m,parts,gr,gc}=current;
 const expected={UU:1,VU:2,UV:2,VV:4,Link:3}[modeTest];assert.equal(parts.length,expected);
 assert.equal(m.length,36);assert.equal(m[0].length,16);
 const sum=arr=>arr.reduce((x,y)=>x+y,0);
 assert.equal(sum(m.flat()),144);m.forEach(r=>assert.equal(sum(r),4));
 for(let j=0;j<16;j++)assert.equal(sum(m.map(r=>r[j])),9);
 for(let i=0;i<36;i++){
  data.joint.click({target:{closest(){return {dataset:{i:String(i)}}}}});
  assert.equal(selected,i);
  assert.equal(data.aPair.value,Math.floor(i/6));assert.equal(data.cPair.value,i%6);
  data.clear.click();assert.equal(selected,-1);data.clear.click();assert.equal(selected,i);
  data.aPair.change();data.cPair.change();assert.equal(selected,i);
  cases++;
  for(let j=0;j<16;j++)if(m[i][j])assert.equal(gr[i],gc[j])
 }
 console.log(modeTest,parts.map(p=>[p.rr.length,p.cc.length,p.cases]))
}
data.aU.click();assert.equal(linked,false);assert.equal(current.parts.length,2);data.link.click();data.link.click();assert.equal(current.parts.length,4);
console.log('Checked all',cases,'row selections and linked controls')
