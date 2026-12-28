const totals=[0,0,0,0];
for(const x of ratios)for(const y of ratios)for(let a=1;a<=108;a++){
 const f=test(a,x,y,true,true),r=test(a,inv(x),inv(y),true,true);
 totals[Number(f.pass)+2*Number(r.pass)]++;
 assert.equal(f.pass,a%f.div===0);assert.equal(r.pass,a%r.div===0);
 assert.equal(f.pass,(a*x[0])%x[1]===0 && (a*x[0]*y[0])%(x[1]*y[1])===0);
 assert.equal(r.pass,(a*x[1])%x[0]===0 && (a*x[1]*y[1])%(x[0]*y[0])===0);
 assert.equal(test(a,x,y,true,false).pass,f.goodC);assert.equal(test(a,x,y,false,true).pass,true)
}
assert.deepEqual(totals,[166302,54876,5142,2208]);
for(const k of ['first','both','none','other','five']){
 data[k].click();let row=['aa','ab','ac','ao','za','zb','zc','zo'].map(k=>data[k].textContent);console.log(k,row.join(' '));
 if(k==='other')assert.equal(data.zo.textContent,'Pass');
 if(k==='first'||k==='five'){data.mid.checked=false;data.mid.input();assert.equal(data.zo.textContent,'Pass')}
 data.whole.checked=false;data.whole.input();assert.equal(data.zo.textContent,'Pass');assert.equal(data.ao.textContent,'Pass')
}
console.log('OK',totals)
