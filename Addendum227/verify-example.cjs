process.chdir(__dirname);
const fs=require('fs'), assert=require('assert'), file=fs.readFileSync('example.html','utf-8');
const data={};for(const m of file.matchAll(/ id="(\w+)"/g))data[m[1]]={opts:[],add(o){this.opts.push(o)},addEventListener(k,f){this[k]=f}};
const document={getElementById(id){return data[id]}}, Option=function(t,v){this.text=t;this.value=v};
eval(file.split('<script>')[1].split('</script>')[0]+
'\n'+fs.readFileSync('example-tests.js','utf8'))
