process.chdir(__dirname);
const fs=require('fs'), assert=require('assert'), html=fs.readFileSync('example.html','utf8');
const data={};for(const m of html.matchAll(/ id="(\w+)"/g))data[m[1]]={add(){},setAttribute(k,v){this[k]=v},querySelector(){return {focus(){}}},addEventListener(k,f){this[k]=f}};
const document={getElementById(k){return data[k]}},Option=function(t,v){this.value=v};
eval(html.split('<script>')[1].split('</script>')[0]+'\n'+fs.readFileSync('example-tests.js','utf8'))
