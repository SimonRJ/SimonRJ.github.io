// Run with node research/tools/test_six.js. Check every selectable state.
const assert=require('node:assert/strict');
const labs=require('../../simons-six/lab.js');
const totals=[[48,100],[84,84,126,126],[36,36,36,36,36],[152,440,256,6],[15,21],[92,92,92,92]];
const decks=[];
let checked=0;
labs.forEach((lab,i)=>totals[i].forEach((expected,j)=>{
  const model=lab(j);
  assert.equal(model.n,expected);
  const set=new Set(),sizes=[];
  for(let k=0;k<expected;k++){
    const [svg,title,text]=model.draw(k);
    assert(svg.startsWith('<svg') && svg.endsWith('</svg>') && title && text);
    assert(!/NaN|undefined/.test(svg));
    if(i===1)sizes.push(text.match(/sizes are (.*?)\./)[1]);
    if(i===4)assert.equal(text.includes('Draw an edge'),title.split('(').length===2);
    set.add(svg);checked++;
  }
  assert.equal(set.size,expected);
  if(i===1)decks.push(sizes.sort());
}));
assert.deepEqual(decks[2],decks[3]);
assert.notDeepEqual(decks[0],decks[1]);
console.log('Verified',checked,'frames.');
