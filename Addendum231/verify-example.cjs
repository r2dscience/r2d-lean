process.chdir(__dirname);
const fs = require("fs"), vm = require("vm"), assert = require("assert");
const page = fs.readFileSync('example.html','utf8');
const data = {};
for (const match of page.matchAll(/<[^>]*id="(\w+)"[^>]*>/g)) data[match[1]]={checked:match[0].includes('checked'), addEventListener(t,f){this[t]=f}};
const env = {document:{getElementById:id=>data[id]}};
vm.runInNewContext(page.split('<script>')[1].split('</script>')[0],env);
assert.equal(data.head.textContent,'The background must double');
for(let mask=0;mask<8;mask++)for(const need of [true,false]){
 const r=env.comparison(mask,need);
 const expected=((mask&4)||(!need&&(mask&1)))?4:(mask&2)?2:null;
 assert.equal(r.best,expected);
 assert.equal(r.required,expected===null?null:expected===2);
 assert.equal(r.cases.length,8);
 r.choices.forEach(c=>{assert.equal(c.n*c.v,8);assert.equal(c.recovers,!need||c.name!=='A');data[c.name].checked=c.admit});
 data.need.checked=need;data.need.change();
 assert.equal(data.traces.innerHTML.split('<tr>').length,9);
 assert.equal(data.head.textContent,expected===null?'No successful replacement':expected===2?'The background must double':'The original group size suffices');
}
console.log('PASS. All 16 alternative families and demands, with eight cases per comparison.');
