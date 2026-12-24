// Source headings, paragraphs and equations stay in publication order.
(() => {
'use strict';
const data=JSON.parse(document.querySelector('#paper-data').textContent);
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
const vocabulary=[
 ['\\sum','Add a term for each allowed index.'],['\\prod','Multiply one factor for each index.'],
 ['\\in','The object on the left belongs to the set on the right.'],['\\subseteq','Every member on the left also belongs to the right.'],
 ['\\lambda','The Greek letter lambda. When it labels a partition, its entries are row lengths.'],
 ['\\mu','The Greek letter mu, often used for a second shape or index.'],
 ['\\leq','Less than or equal to.'],['\\geq','Greater than or equal to.'],['\\neq','Different from.'],
 ['\\rightarrow','The arrow points from the starting object to the target.'],
 ['\\cup','Take members of either set.'],['\\cap','Keep only common members.'],
 ['\\infty','Infinity indicates that there is no finite endpoint.'],
 ['\\binom','Count unordered choices of a fixed size.'],['\\mathbb{Z}','The integers, including zero and negative numbers.'],
 ['\\mathbb{R}','The real numbers.'],['\\emptyset','The set with no members.'],
 ['\\forall','For every allowed choice.'],['\\exists','At least one such choice exists.']
];
const moves=[
 [/\b(?:conversely|reverse implication)/i,'Reverse direction','Start with the previous conclusion as an assumption. This direction needs its own argument to establish equivalence.'],
 [/\b(?:contradiction|contrary|contradicts)\b/i,'Contradiction','Find the assumption that the authors want to rule out. The incompatible conclusions show why it cannot hold.'],
 [/\b(?:induct|base case)/i,'Induction','Identify what gets smaller and what stays fixed. The first case starts the argument, and the reduction carries it to larger cases.'],
 [/\b(?:bijection|bijective|inverse map)/i,'Pairing objects','Check both directions. Recovering the input guarantees that the rule never collapses two choices into one.'],
 [/\b(?:suffices|enough to|reduce to)\b/i,'Reduction','The next claim is a new target. Follow the implication back to see why proving it would settle the previous one.'],
 [/\b(?:coefficient|generating function|generating series)/i,'Reading a coefficient','Pick one power and keep only the terms that contribute to it. This turns a statement about an entire series into a question about one number.'],
 [/\b(?:if and only if|equivalent)\b/i,'Two directions','Each condition forces the other. Look for the point where the argument switches direction.'],
 [/\b(?:for example|for instance|example)\b/i,'Worked case','Keep the example’s choices fixed and trace them through the definition. The general proof must allow all the other choices too.'],
 [/\b(?:define|denote|called|write for)\b/i,'New notation','Identify the input, the operation and the name given to its output. Later occurrences of the name stand for this whole construction.'],
 [/\b(?:it follows|therefore|consequently|hence|implies)\b/i,'Consequence','Read backwards to locate the condition just established and the earlier rule that uses it.']
];
function explain(text){
 const term=data.terms.find(([key])=>new RegExp('\\b'+key,'i').test(text));
 const move=moves.find(([test])=>test.test(text));
 return {...(term?{say:term[1]}:{}),...(move?{detail:move[2]}:{})};
}
// Name the numbered results that a passage relies on.
function cited(text){
 const hits=[...new Set(text.match(/(?:Theorem|Lemma|Proposition|Corollary|Remark|Example|Conjecture|Observation) [A-D\d]+\.\d+/g)||[])].filter(k=>data.guide[k]);
 return hits.length?{detail:'Mentioned here: '+hits.map(k=>'<b>'+k+'</b>, “'+data.guide[k].head+'”').join('; ')+'.'}:{};
}
// Notes whose label starts with ~ belong to the passage containing those words.
const passages=Object.entries(data.guide||{}).filter(([k])=>k[0]==='~').map(([k,g])=>[k.slice(1),g]);
function plain(node){
 const copy=node.cloneNode(true);
 for(const m of copy.querySelectorAll('[data-tex]'))m.textContent='$'+m.dataset.tex+'$';
 for(const m of copy.querySelectorAll('span.math'))m.textContent='$'+m.textContent.trim().slice(2,-2)+'$';
 return copy.textContent.replace(/\s+/g,' ');
}
function passage(node){
 if(!passages.length)return [];
 const text=plain(node);return passages.filter(([k])=>text.includes(k)).map(([,g])=>g);
}
window.studySentence=node=>{
 const text=node.textContent;
 if(data.guide){
  const own=passage(node);
  if(!own.length)return cited(text);
  const why=own.map(g=>g.why).filter(Boolean).join(' '),viz=own.find(g=>g.viz)?.viz;
  return {kind:own[0].kind,head:own[0].head,say:own.map(g=>g.say).join(' '),why:why||undefined,viz,...cited(text)};
 }
 const move=moves.find(([test])=>test.test(text));
 return {...explain(text),...(move?{head:move[1]}:{})};
};
// Use the nearest notation introduced by the paper, including local changes of convention.
const symbols=new Map(),definitions=new Map();
const normal=s=>s.trim().replace(/\s+/g,' ');
function readMath(m){
 const tex=m.getAttribute('alttext')||m.dataset.tex||m.textContent.trim().slice(2,-2);
 return normal(tex);
}
function collectNotation(body){
 for(const p of body.querySelectorAll('p')){
  for(const m of p.querySelectorAll('math,span.math')){
   const key=readMath(m);
   if(!key||key.length>35)continue;
   const before=m.previousSibling?.textContent||'',after=m.nextSibling?.textContent||'';
   if(/(?:let|write|denote|define|where|here|set|take)\s*$/i.test(before)&&/^\s*(?:be |denote|stand|is |counts?|represents?|for )/i.test(after)){
    const sense=normal(after.split(/[.;:\n]/)[0]);
    if(sense.length>11&&sense.length<160){
     const wording=sense.replace(/^(?:be |for )/i,'is ');
     symbols.set(key,wording);
    }
   }
   if(symbols.has(key))definitions.set(m,symbols.get(key));
  }
 }
}
const patterns=[
 [/\\(?:sum|prod)\b/,'Index and range','Start with one allowed index. Calculate its term, then repeat for each permitted value.'],
 [/\\(?:binom|choose)\b/,'Choosing a subset','The lower entry tells you how many to select. Changing the order of selection gives the same subset.'],
 [/\\(?:iff|Leftrightarrow)\b/,'Equivalence','Read this twice, first from left to right and then back. Each side is enough to establish the other.'],
 [/\\(?:mapsto|longmapsto)\b/,'Image of an input','Try one permitted input on the left and apply the rule to see what comes out on the right.'],
 [/\\(?:subseteq|supseteq|subset|supset)\b/,'Containment','The narrow end points to the smaller set. Check membership one object at a time.'],
 [/\\(?:frac|dfrac|tfrac)\b/,'A quotient','Check where the denominator can vanish. For polynomial quotients, look for what guarantees the division is exact.'],
 [/\\(?:geqslant|geq|ge|le|leq|leqslant)\b|[<>]/,'A bound','The narrow end points to the smaller quantity. A bar below the sign also allows equality.'],
 [/\\(?:times|otimes)\b/,'Combining objects','Identify the two inputs. For a Cartesian product one choice from each input gives an ordered pair. A circled cross denotes a tensor product in linear algebra.'],
 [/\\(?:in|notin)\b/,'Membership','Read the object first, then the set. A slash across the membership sign excludes the object.'],
 [/\\(?:colon|to|rightarrow)\b/,'Direction of a map','When this describes a function, the input comes from the set before the arrow and the output belongs to the set after it.'],
 [/\\(?:det|operatorname\{det\})/,'A determinant','Think of the two-by-two case. Multiply down each diagonal and subtract the second product from the first.'],
 [/\\(?:cdots|ldots|dots)\b/,'A pattern continues','Write out the first missing term. Check whether the last visible index ends the list or the pattern continues indefinitely.'],
 [/=/,'An equality','Identify what each side represents. The equation lets the proof replace either expression by the other under the stated assumptions.'],
 [/_/,'An indexed object','The lowered part is an index or label. Locate it in the surrounding definition to see which member of the family is being used.']
];
window.studyMath=(m,tex,context)=>{
 if(!tex)return {};
 const term=definitions.get(m),rule=patterns.find(([r])=>r.test(tex));
 const head=rule?.[1]||'Notation';
 const clue=term?'In the preceding notation this expression '+esc(term)+'.':rule?.[2];
 return {head:head+' · '+context.head,...(clue?{detail:clue}:{})};
};
window.bindStudy=(P,body,mark)=>{
 collectNotation(body);
 const notes=P.x;
 const describe=(kind,head,say,why)=>({kind,head:esc(head),say:esc(say),why:esc(why)});
 mark(body,'front');notes.front=describe('Paper',P.heading,P.lead,P.outcome);
 // Reviewed notes are keyed by the paper's own numbering. Containers become
 // regions too, so a second tap zooms out to the statement, proof or section.
 const label=n=>n?.textContent.replace(/\s+/g,' ').match(/(?:Theorem|Lemma|Proposition|Corollary|Remark|Example|Definition|Conjecture|Observation|Problem|Question|Claim|Algorithm|Fact|Notation|Construction) [A-DIV\d]+(?:\.\d+)?/)?.[0];
 const secKey=n=>{const m=n.id.replace(/^src-/,'').match(/^([SA])(\d+)(?:\.SS(\d+))?$/);
  if(!m)return '';
  const top=m[1]==='A'?String.fromCharCode(64+Number(m[2])):m[2];
  return m[3]?'§'+top+'.'+m[3]:m[1]==='A'?'App '+top:'§'+top};
 const proofKey=new Map();
 if(P.guide){
  let last='';
  for(const n of body.querySelectorAll('section,.ltx_theorem,.ltx_proof')){
   let key='';
   if(n.matches('.ltx_theorem'))key=last=label(n.querySelector('.ltx_title'))||'';
   else if(n.matches('.ltx_proof')){key='pf '+(label(n.querySelector('.ltx_title'))||last);proofKey.set(n,key)}
   else key=secKey(n);
   const g=P.guide[key];
   if(!g)continue;
   const rid='g-'+key.replace(/§/,'s').replace(/[^\w]+/g,'-').toLowerCase();
   if(notes[rid])continue;
   notes[rid]={...g};mark(n,rid);
   if(g.viz)P.figures[g.viz]||=rid;
  }
 }
 const own=g=>g&&{...g,own:true};
 // Papers set from LaTeX have numbered headings and bold statement names instead of nested sections.
 const where=new Map();
 if(P.guide&&!body.querySelector('section,.ltx_theorem')){
  let sec=[],stmt='',inside=false;
  for(const n of body.querySelectorAll('h1,h2,h3,p,table,li')){
   const num=n.matches('h1,h2,h3')&&n.querySelector('.header-section-number')?.textContent.trim();
   if(n.matches('h1,h2,h3')){sec=num?['§'+num,'§'+num.split('.')[0]]:[];stmt='';inside=false;where.set(n,sec);continue}
   const proof=n.closest('.proof'),name=!proof&&n.querySelector('strong,b')===n.firstElementChild?label(n.firstElementChild):'';
   if(name){stmt=name;inside=true}
   const about=proof&&label(proof.querySelector('em,i'))||stmt;
   where.set(n,[...(proof?['pf '+about]:name?[name]:[]),...sec]);
  }
 }
 function nearest(el,role){
  if(role==='Source'||role==='Table')return null;
  const one=el.matches('p,li')?passage(el):[];
  if(one.length===1)return {...own(one[0]),passage:true};
  const tag=el.matches('table.ltx_eqn_table')&&[...el.querySelectorAll('.ltx_tag')].map(t=>t.textContent.trim()).find(t=>P.guide[t]);
  if(tag)return own(P.guide[tag]);
  const th=el.closest('.ltx_theorem');
  if(th){const g=P.guide[label(th.querySelector('.ltx_title'))];if(g)return g}
  const pf=el.closest('.ltx_proof');
  if(pf){const key=proofKey.get(pf)||'';const g=P.guide[key]||P.guide[key.slice(3)];if(g)return g}
  for(let s=el.closest('section');s;s=s.parentElement?.closest('section')){const g=P.guide[secKey(s)];if(g)return g}
  for(const key of where.get(el)||[]){const g=P.guide[key];if(g)return {...g,proof:key.startsWith('pf ')}}
  return null;
 }
 const blocks=[...body.querySelectorAll('h1,h2,h3,h4,h5,h6,.ltx_title_abstract,.ltx_authors,p,figure,table,pre,li:not(:has(p)),.ltx_title_theorem,.ltx_title_proof,.ltx_title_lemma,.ltx_title_definition')];
 let section=P.heading,sectionText='',n=0;
 const links=[],excerpt=n=>n.textContent.replace(/\s+/g,' ').trim().slice(0,160);
 // The section buttons typeset $...$, so a formula in a heading goes in as its TeX.
 const sectionName=el=>{
  const copy=el.cloneNode(true);
  for(const m of copy.querySelectorAll('[data-tex],math[alttext]'))if(copy.contains(m))m.replaceWith('$'+(m.dataset?.tex||m.getAttribute('alttext'))+'$');
  return excerpt(copy).replace(/\\[()]/g,'');
 };
 for(const el of blocks){
  const text=excerpt(el);if(!text&&!el.querySelector('math,img'))continue;
  const id='passage'+(++n);
  mark(el,id);
  if(el.matches('.title,.ltx_title_document,.author,.ltx_authors')){
   notes[id]=describe('Front page',P.heading,P.lead,P.outcome);continue;
  }
  const heading=el.matches('h1,h2,h3,h4,h5,h6,.ltx_title_abstract')&&!el.closest('.ltx_theorem,.ltx_proof');
  if(heading){
   section=text;sectionText=text.toLowerCase();
   if(el.matches('h1,h2,.ltx_title_abstract'))P.roadmap.push([id,sectionName(el),el.matches('.ltx_title_abstract,.unnumbered,.ltx_title_bibliography')?'Overview':'Go to section']);
  }
  const role=el.closest('.ltx_bibitem')||/^(references|bibliography)/i.test(section)?'Source':
   heading?'Section':el.matches('figure')?'Figure':el.matches('table.ltx_eqn_table')?'Equation':el.matches('table')?'Table':
   el.closest('.ltx_proof')||/^proof/i.test(text)?'Proof':el.closest('.ltx_theorem')||/^(theorem|lemma|proposition|corollary)/i.test(text)?'Statement':'Passage';
  const why={Source:'Follow the reference for the original result or method that this paper uses.',Statement:'The assumptions restrict when this claim is valid. The conclusion is what later steps can use.',Proof:'This passage justifies the preceding claim. Track how its assumptions enter the argument.',Table:'Read the headings first. Follow a single row across before comparing different cases.',Figure:'Use the caption to match each label to the object in the argument.',Equation:'Read the two sides separately. A chain of equalities describes different ways of computing the same expression.'}[role];
  const g=P.guide&&nearest(el,role);
  if(g){
   const lead=role==='Proof'&&!g.passage?'A step in this proof. ':'';
   notes[id]={kind:role==='Passage'?'Text':role==='Statement'?g.kind:role,head:g.head,say:lead+g.say,...(g.deep?{deep:g.deep}:{}),...(g.why?{why:g.why}:{}),...cited(el.textContent)};
   if(g.own&&g.viz){notes[id].viz=g.viz;P.figures[g.viz]||=id}
   continue;
  }
  const term=P.terms.find(([key])=>sectionText.includes(key.toLowerCase()));
  notes[id]={...describe(role,section,term?.[1]||P.lead,why||P.outcome),...explain(el.textContent.slice(0,1400))};
  if(role!=='Source')links.push([id,text.toLowerCase()]);
 }
 for(const [j,key] of P.keys.entries()){
  if(P.figures[key]||P.guide)continue;
  const word=P.terms[j][0].toLowerCase();
  const pick=links.find(([id,t])=>t.includes(word)&&!notes[id].viz)||links.find(([id])=>!notes[id].viz);
  const id=pick[0];P.figures[key]=id;
  notes[id]={...notes[id],head:window.paperScenes[key].title,say:P.terms[j][1],viz:key};
 }
 const formulas=[...body.querySelectorAll('math,span.math')].map(m=>[m.getAttribute('alttext')||m.textContent,m.closest('[data-r]').dataset.r]);
 for(const [symbol,definition] of vocabulary){
  const hit=formulas.find(([s])=>s.includes(symbol)&&!/[a-zA-Z]/.test(s.charAt(s.indexOf(symbol)+symbol.length)));
  if(hit)P.glossary.push([symbol==='\\binom'?'\\binom{n}{k}':symbol,definition,hit[1]]);
 }
};
window.paperScenes={};
window.visualLessons={};
// Each diagram uses the same four states for the large view and the sidebar.
const teal='#006f68',ink='#19324e',plum='#6545a7',rust='#ae4325',pale='#e1e9f1',mint='#b6ebdb',gold='#ffdb8e',white='#fff';
const library={};
function scene(key,title,steps,question,options,answer,render){
 library[key]={title,steps,question,options,correct:answer,render};
}
function art(item,i){
 let s='';
 const line=(x,y,u,v,c=ink,w=2)=>s+='<line x1="'+x+'" y1="'+y+'" x2="'+u+'" y2="'+v+'" stroke="'+c+'" stroke-width="'+w+'" stroke-linecap="round"/>';
 const path=(d,c=teal,w=3,f='none')=>s+='<path d="'+d+'" fill="'+f+'" stroke="'+c+'" stroke-width="'+w+'" stroke-linejoin="round"/>';
 const txt=(x,y,v,c=ink,r=15)=>s+='<text text-anchor="middle" dominant-baseline="central" font-family="Inter, sans-serif" font-weight="600" font-size="'+r+'" x="'+x+'" y="'+y+'" fill="'+c+'">'+v+'</text>';
 const rect=(x,y,w,h,c=pale)=>s+='<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" rx="5" fill="'+c+'"/>';
 const node=(x,y,v,c=teal,r=15,t=white)=>{s+='<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+c+'"/>';txt(x,y,v,t,14)};
 const arrow=(x,y,u,v,c=ink)=>{let a=Math.atan2(v-y,u-x);line(x,y,u,v,c,3);for(const b of [a+.52,a-.52])line(u,v,u-10*Math.cos(b),v-10*Math.sin(b),c,3)};
 const label=v=>txt(160,170,v,ink,14);
 item.render(i,{line,path,txt,rect,node,arrow,label});
 return s;
}
const tiles=(rows,paint)=>{let k=0;rows.forEach((len,y)=>{for(let x=0;x<len;x++)paint(x,y,++k)})};
function boxes(mode){
 return (i,{rect,txt,label})=>{
  let rows=mode==='shape'?[4,1,1]:[4,2,1];
  tiles(rows,(x,y,k)=>{
   let t=mode==='transpose'&&i>=2;
   let a=84+(t?y:x)*38,b=5+(t?x:y)*36;
   let hot=mode==='rank'?i===1&&y===0||i>=2&&x===0:mode==='crank'?i===1&&y===2||i>=2&&y!==2:mode==='shape'?i===1&&x>0||i===2&&y>0||i===3:mode==='checker'?(x+y)%2===0:i>0&&y===0;
   rect(a,b,35,33,hot?teal:pale);
   txt(a+17,b+16,mode==='checker'?(i===0?'':hot?'+':'−'):mode==='transpose'?k:'•',hot?white:ink,17);
  });
  label(({rank:['4 + 2 + 1 = 7','Longest row = 4','Number of rows = 3','Rank = 4 − 3 = 1'],crank:['4 + 2 + 1','One part equal to 1','Two parts larger than 1','Crank = 2 − 1 = 1'],checker:['Alternate colours','4 plus signs','3 minus signs','BG-rank = 4 − 3 = 1'],shape:['One corner','Arm = 3','Leg = 2','1 + 3 + 2 = 6 cells'],transpose:['Rows of 4, 2, 1','Follow the first row','It becomes a column','Rows of 3, 2, 1, 1']})[mode][i]);
 };
}
scene('rank','Find the rank',['Split seven into 4, 2 and 1. Each row represents one part.','The first row has length four.','Count the three rows. The rank is the width minus the height.','Four minus three gives a rank of one.'],'What is the rank?',['1','3','7'],0,boxes('rank'));
scene('checker','Alternate the signs',['Fill a shape with alternating colours.','Count four green squares, starting at the top left.','The other three squares contribute minus one each.','One more plus than minus remains. That difference is the BG-rank.'],'What is the signed total?',['7','1','0'],1,boxes('checker'));
scene('crank','Count the ones first',['Use the partition 4 + 2 + 1.','There is one part equal to one. Use that count as the threshold.','Two parts exceed the threshold. Subtract the number of ones.','The crank is one. If there were no ones, we would use the largest part instead.'],'What is the crank?',['4','2','1'],2,boxes('crank'));
scene('shape','Read a hook shape',['Start at the corner shared by the first row and column.','Three boxes extend to the right.','Two boxes extend down. Include the corner just once.','The partition (4, 1, 1) has six boxes and no two-by-two square.'],'How many boxes in all?',['5','6','7'],1,boxes('shape'));
scene('transpose','Turn rows into columns',['Label every cell so we can track it.','The first row holds four entries.','Reflect across the diagonal. Labels 1 to 4 now run down the side.','All seven labels survive. Matching statistics may require further rearrangements.'],'How long is the new first row?',['3','4','7'],0,boxes('transpose'));
scene('bars','Test the middle count',['A coefficient list records counts for successive degrees.','Square the middle count of six.','Compare with the two neighbouring counts multiplied together.','The middle square is 36 and the product is 16. This triple passes the log-concavity test.'],'Which is larger?',['4 × 4','6 × 6','Equal'],1,(i,{rect,txt,label})=>{
 [1,4,6,4,1].forEach((v,j)=>{const x=29+56*j;rect(x,126-16*v,38,16*v,i&&j===2?teal:i>=2&&(j===1||j===3)?plum:pale);txt(x+19,114-16*v,v);txt(x+19,140,j,ink,12)});
 label(['Degree','6 × 6 = 36','4 × 4 = 16','36 ≥ 16'][i]);
});
scene('factor','Stack shifted copies',['Write one copy of 1 + q + q². Each tile contributes one.','Multiplying by q shifts a copy right by one column.','Add the two rows one column at a time.','The product (1 + q)(1 + q + q²) has coefficients 1, 2, 2, 1.'],'What is the coefficient of q²?',['1','2','3'],1,(i,{rect,txt,label})=>{
 ['1','q','q²','q³'].forEach((v,j)=>{let x=56+j*58;txt(x+17,19,v);if(j<3)rect(x,37,35,32,teal);if(i&&j>0)rect(x,74,35,32,plum);if(i>=2)txt(x+17,129,i===2&&j===2?'?':[1,2,2,1][j])});label(['Original row','Add a shifted copy','Count each column','1 + 2q + 2q² + q³'][i]);
});
scene('arcs','Compare two pairs',['Put four ordered labels on a line.','Join 1 to 3 and 2 to 4. The endpoints alternate.','Keep the labels fixed. Pair 1 with 4 instead.','Pairing 2 with 3 puts the shorter arc entirely inside the longer one.'],'Which partner for 2 makes a nested pair?',['1','4','3'],2,(i,{path,node,label})=>{
 if(i===1){path('M40 120 Q120 -45 200 120');path('M120 120 Q200 -45 280 120',plum)}
 if(i>=2)path('M40 120 Q160 -80 280 120');
 if(i===3)path('M120 120 Q160 28 200 120',plum);
 [1,2,3,4].forEach((v,j)=>node(40+80*j,120,v,ink));label(['Ordered endpoints','Interleaving','Outer pair','Nested pairs'][i]);
});
scene('matrix','Two ways through a square',['Choose one cell in each row and each column.','The main diagonal contributes three times two.','The other diagonal contributes one times four. A permanent adds the two products.','The permanent is ten. A determinant would subtract the second product and give two.'],'What is the permanent?',['2','10','24'],1,(i,{rect,txt,label})=>{
 [3,1,4,2].forEach((v,j)=>{let x=99+64*(j%2),y=13+64*Math.floor(j/2),active=j===0||j===3;rect(x,y,58,58,active&&i?teal:!active&&i>=2?plum:pale);txt(x+29,y+29,v,(active?i:i>=2)?white:ink,21)});
 label(['One choice per row and column','3 × 2 = 6','1 × 4 = 4','6 + 4 = 10'][i]);
});
scene('perm','Spot the inversions',['Read the columns in order. The height of each dot is its value.','Three comes before one, so this pair is inverted.','Three also comes before two. Now check one and two.','The pair 1, 2 is increasing. There are exactly two inversions.'],'How many inversions are there?',['1','2','3'],1,(i,{node,line,label})=>{
 const pts=[[72,25],[160,127],[248,76]];
 for(const [x,y] of pts){line(x,15,x,144,pale);line(50,y,270,y,pale)}
 if(i)line(...pts[0],...pts[1],teal,4);if(i>1)line(...pts[0],...pts[2],plum,4);
 pts.forEach(([x,y],j)=>node(x,y,[3,1,2][j],ink));label(['3, 1, 2','3 comes before 1','3 comes before 2','Two inverted pairs'][i]);
});
scene('swap','Track the order',['Start with three different letters.','Swap neighbours A and B.','Swap A and C. Each swap changes the sign for anticommuting letters.','Two sign changes cancel. Ordinary commuting letters would keep the plus sign throughout.'],'What sign remains after two swaps?',['Plus','Minus'],0,(i,{node,txt,label})=>{
 ['ABC','BAC','BCA'].forEach((row,j)=>{if(j<=i){txt(52,29+48*j,j===1?'−':j===2&&i===2?'?':'+',ink,22);[...row].forEach((v,k)=>node(105+57*k,29+48*j,v,{A:teal,B:plum,C:rust}[v],19))}});
 label(['Starting order','One swap','Two swaps','(−1) × (−1) = +1'][i]);
});
scene('match','Pair a permutation',['Arrange six labels in a circle.','Exchange 1 with 4 and 2 with 3. Leave 5 and 6 fixed.','Follow 1 to its partner. Apply the same exchange again.','Each pair swaps back. Applying this permutation twice restores all six labels.'],'Where does 1 finish after two moves?',['4','1','2'],1,(i,{line,node,label})=>{
 const pts=Array.from({length:6},(_,j)=>[160+87*Math.sin(j*Math.PI/3),78-61*Math.cos(j*Math.PI/3)]);
 if(i){line(...pts[0],...pts[3],plum,4);line(...pts[1],...pts[2],teal,4)}
 pts.forEach(([x,y],j)=>node(x,y,j+1,j===[-1,0,3,0][i]?rust:j>3?ink:teal));label(['Six labels','Two swaps and two fixed points','1 → 4','1 → 4 → 1'][i]);
});
scene('chain','Cover a list with rising runs',['Read 2, 4, 1, 3 from left to right.','Take 2 then 4. These two values rise.','The unused values are 1 and 3. Can they form a second rising run?','Two separate runs cover all four positions, with no position used twice.'],'How many positions can two runs cover?',['2','3','4'],2,(i,{line,node,label})=>{
 const pts=[[45,94],[122,22],[198,130],[275,58]];
 if(i)line(...pts[0],...pts[1],teal,5);if(i===3)line(...pts[2],...pts[3],plum,5);
 pts.forEach(([x,y],j)=>node(x,y,[2,4,1,3][j],j<2&&i?teal:j>=2&&i>=2?plum:ink,18));label(['Read from left to right','First run','Two remaining positions','2 → 4     and     1 → 3'][i]);
});
scene('quiver','Mutate the middle vertex',['A points to B and B points to C. A is a source.','The path through B adds a shortcut from A to C.','Reverse the two arrows touching B. Leave the shortcut alone.','Every vertex now has one incoming and one outgoing arrow. No opposite pair needs cancellation.'],'How many sources remain?',['0','1','2'],0,(i,{arrow,node,label})=>{
 for(const a of [[69,111,142,44],[178,44,251,111]]){if(i>=2)a.push(...a.splice(0,2));arrow(...a,teal)}
 if(i)arrow(75,125,245,125,plum);
 node(50,125,'A',ink,20);node(160,29,'B',teal,20);node(270,125,'C',ink,20);
 label(['A source and a sink','Add a shortcut','Reverse at B','A directed cycle'][i]);
});
scene('cycle','Close the last gap',['Begin with four isolated vertices.','Three edges connect them into a path.','Add the remaining edge to return to the starting point.','A cycle has appeared. Removing any one edge gives a spanning tree.'],'How many edges must we remove to get a tree?',['0','1','2'],1,(i,{line,node,label})=>{
 const pts=[[90,24],[230,24],[230,129],[90,129]];
 if(i)pts.forEach((a,j)=>{if(j<3||i>1)line(...a,...pts[(j+1)%4],j===3?rust:teal,5)});
 pts.forEach(([x,y],j)=>node(x,y,j+1,ink));label(['Four vertices','A path','Close the cycle','Four vertices · four edges'][i]);
});
scene('faces','Count a tetrahedral shell',['Project the four corners into the plane. The middle dot represents the top corner.','Join every pair. The base has three edges and the top adds three more.','Three triangles meet the top corner. Remember the base underneath.','Four vertices minus six edges plus four faces gives two, the Euler characteristic of a sphere.'],'How many triangular faces are there?',['3','4','6'],1,(i,{path,line,node,label})=>{
 let p=[[160,17],[48,136],[272,136],[160,89]];
 if(i>=2)path('M160 17 L48 136 L272 136Z',teal,2,mint);
 if(i)for(let j=0;j<3;j++){line(...p[j],...p[(j+1)%3],ink,3);line(...p[j],...p[3],teal,3)}
 p.forEach(([x,y],j)=>node(x,y,'ABCD'[j],j===3?plum:ink,13));label(['4 corners','6 edges','3 sides + a base','4 − 6 + 4 = 2'][i]);
});
scene('interval','Two independent choices',['Start with a face A.','We may add B or C separately.','We may also add both. Remember that adding neither is allowed.','The interval contains A, AB, AC and ABC. Each optional vertex doubles the count.'],'How many faces in this interval?',['2','3','4'],2,(i,{line,rect,txt,label})=>{
 let p=[[160,135],[83,79],[237,79],[160,23]];
 if(i)for(const j of [1,2]){line(...p[0],...p[j]);if(i>=2)line(...p[j],...p[3])}
 p.forEach(([x,y],j)=>{if(i>=[0,1,1,2][j]){rect(x-27,y-16,54,32,j===3?plum:teal);txt(x,y,['A','AB','AC','ABC'][j],white)}});
 label(['Required face','One extra vertex','Both extra vertices','2 × 2 = 4 choices'][i]);
});
scene('colour','Colour a path',['A proper colouring gives neighbours different colours.','Give the first vertex colour A. Only two colours are available.','The next two vertices must be B then A.','The fourth vertex must be B. Swapping every colour gives the only other two-colour assignment.'],'Which colour finishes the path?',['A','B'],1,(i,{line,node,label})=>{
 line(46,81,274,81,ink,5);for(let j=0;j<4;j++){let on=j<[0,1,3,4][i];node(46+76*j,81,on?'ABAB'[j]:'?',on?j%2?plum:teal:ink,25)}
 label(['Four vertices','Start with A','Alternate along edges','A B A B   or   B A B A'][i]);
});
scene('independent','Choose without touching',['The empty choice counts once.','Each of three vertices can be chosen on its own.','To choose two, avoid both edges.','Only the endpoints can be chosen together. The counts give 1 + 3x + x².'],'How many pairs work?',['1','2','3'],0,(i,{node,line,label,txt})=>{
 line(64,67,256,67,ink,5);
 for(let j=0;j<3;j++){let on=i===1||i===2&&j===0||i===3&&j!==1;node(64+96*j,67,'ABC'[j],on?teal:ink,24)}
 txt(160,127,['∅','{A}     {B}     {C}','{A, ?}','{A, C}'][i]);label(['One empty set','Three singletons','A pair without an edge','1 + 3x + x²'][i]);
});
scene('progress','Hunt for equal gaps',['Read the integers from 1 through 7. Letters indicate the two colours.','Start at 1 and take a step of size three to 4.','Keep the gap equal to three.','Positions 1, 4 and 7 all have colour A. This is a three-term example of the longer patterns in the paper.'],'Where does the next step land?',['5','6','7'],2,(i,{node,txt,path,label})=>{
 [...'ABBAABA'].forEach((a,j)=>{node(31+j*43,91,a,a==='A'?teal:plum,17);txt(31+j*43,127,j+1)});
 if(i)path('M31 68 Q95 -11 160 68',rust);
 if(i===3)path('M160 68 Q225 -11 289 68',rust);
 label(['Seven integers','1 + 3 = 4','4 + 3 = ?','1, 4, 7'][i]);
});
scene('residue','Sort boxes by diagonal',['Draw 4 = 3 + 1. Each box has a column number and a row number.','Subtract row from column. Going right adds one and going down subtracts one.','Take remainders after dividing by 5. The box marked −1 becomes 4.','Two times (1 − 1), plus 1, minus 0, plus 1 gives a crank of 2.'],'Which label does −1 get?',['1','4','5'],1,(i,{rect,txt,label})=>{
 [[0,0],[1,0],[2,0],[0,1]].forEach(([x,y])=>{const d=x-y,v=i===0?'':i===1?String(d).replace('-','−'):String((d+5)%5);rect(92+x*48,18+y*48,44,44,i>1?[teal,plum,ink,rust,rust][(d+5)%5]:pale);txt(114+x*48,40+y*48,v,i>1?white:ink,19)});
 label(['Rows of 3 and 1','Column − row','Labels 0, 1, 2 and 4','1 + 2(1 − 1) + 1 − 0 = 2'][i]);
});
scene('divide5','Bundles of five',['Five cranks sit at −2, −1, 2, 5 and 6. Each bar shows how many partitions have that crank.','Lay down a bundle covering −2 to 2, and another covering 2 to 6.','The bundles cover 0, 1, 3 and 4 too, where there was nothing.','Subtract one bundle covering 0 to 4. Now every column matches. The bundle counts are 1, −1 and 1.'],'Which bundle has to be subtracted?',['−2 to 2','0 to 4','2 to 6'],1,(i,{rect,txt,label})=>{
 const c={'-2':1,'-1':1,2:1,5:1,6:1};
 for(let v=-2;v<=6;v++){const x=16+(v+2)*32;rect(x,15,28,c[v]?24:3,c[v]?teal:pale);txt(x+14,55,String(v).replace('-','−'),ink,12)}
 if(i>0){rect(16,72,156,17,plum);rect(144,93,156,17,plum)}
 if(i>2)rect(80,114,156,17,rust);
 label(['Cranks of the five-cores of 9','Two bundles','Four gaps are covered','1 − 1 + 1 = 1 bundle in total'][i]);
});
scene('nine','How many factors can go?',['Ten factors 1/D are available. Each one adds positive terms.','Remove eight. An explicit formula shows that nothing is negative.','Remove a ninth. A few terms go short, but others cover them.','Remove the tenth and one coefficient becomes −4. Nine is the most you can remove.'],'What is the largest safe number?',['8','9','10'],1,(i,{rect,txt,label})=>{
 const gone=[0,8,9,10][i];for(let j=0;j<10;j++){const x=22+(j%5)*57,y=22+Math.floor(j/5)*57,off=j<gone;rect(x,y,48,44,off?(gone===10?rust:pale):teal);txt(x+24,y+22,off?'×':'1/D',off&&gone<10?ink:white,15)}
 label(['10 factors','8 removed: positive','9 removed: still positive','10 removed: a −4 appears'][i]);
});
scene('gr37','Count the new elements',['Start with the constant 1. There is one element.','Allow the degree-one tool. It adds 3 × 4 = 12, making 13.','Allow the degree-two tool. It adds 3 × 6 = 18, making 31.','The last tool adds 1 × 4 = 4. The total is 35, the size of the whole ring for Gr(3, 7).'],'How many does the second tool add?',['12','18','31'],1,(i,{rect,txt,label})=>{
 [1,12,18,4].forEach((v,j)=>{const x=36+j*66;if(j<=i){rect(x,122-v*5.4,48,v*5.4,j===i?teal:plum);txt(x+24,112-v*5.4,v)}txt(x+24,137,j?'≤ '+j:'start',ink,13)});
 label(['1','1 + 12 = 13','13 + 18 = 31','31 + 4 = 35'][i]);
});
scene('unlock','Unlock tools by degree',['Allow only the tool e₁. You can make its powers.','Those powers are not everything of degree 2.','Allow e₂ as well. New products appear, such as e₁e₂.','Each stage contains the one before. The question is how much is new.'],'Which stage first contains e₂?',['Stage 1','Stage 2','Stage 3'],1,(i,{rect,txt,label})=>{
 [['e₁',0],['e₁²',0],['e₁³',0],['e₂',2],['e₁e₂',2],['e₂²',2]].forEach(([v,s],j)=>{const on=i>=s;rect(38+(j%3)*84,17+Math.floor(j/3)*62,74,50,on?(s?plum:teal):pale);txt(75+(j%3)*84,42+Math.floor(j/3)*62,on?v:'?',on?white:ink,18)});
 label(['Stage 1','What is missing?','Stage 2','Stage 1 sits inside stage 2'][i]);
});
scene('cancel','Two factors cancel',['Take a fraction with one factor for each variable.','Give y₂ the same value as x₂.','The matching factors cancel.','A smaller fraction of the same kind is left. That is one step of the induction.'],'How many factors remain on top?',['1','2','3'],0,(i,{line,rect,txt,label})=>{
 line(60,75,260,75,ink,3);
 [0,1].forEach(j=>{const hot=i>0&&j===1,gone=i>2&&j===1;if(gone)return;[['y',32],['x',90]].forEach(([v,y])=>{rect(68+j*96,y-6,86,32,hot?rust:v==='x'?teal:plum);txt(111+j*96,y+10,'1 − '+(i>0&&j===1?'t':v+(j?'₂':'₁'))+'z',white,14)});if(i===2&&j===1){line(164,122,250,26,ink,4)}});
 label(['Two on top, two below','Set x₂ = y₂ = t','They cancel','One on top, one below'][i]);
});
scene('peel','Clear the way to an arrow',['Arrows run a to b, b to i, and i to j. We want i to become a source.','Nothing enters a, so a is a source. Flip its arrow.','Now nothing enters b. It is a source, so flip both of its arrows.','Nothing enters i any more. It is a source, and the arrow from i to j never changed.'],'Which vertex do we flip second?',['a','b','i'],1,(i,{arrow,node,label})=>{
 const x=[38,120,202,284];
 [[0,1,i===1],[1,2,i>=2],[2,3,false]].forEach(([p,q,back])=>{const c=p===2?rust:ink;back?arrow(x[q]-19,78,x[p]+21,78,c):arrow(x[p]+19,78,x[q]-21,78,c)});
 ['a','b','i','j'].forEach((v,j)=>node(x[j],78,v,j===[0,1,2,2][i]&&i!==0||i===0&&j===0?teal:plum,18));
 label(['Start at the free end','a flipped, b is next','b flipped','i is a source'][i]);
});
scene('hess','Does the shuffle fit?',['The column heights 3, 3, 4, 4 make a staircase of grey boxes.','The shuffle 3142 puts its ones in rows 3, 1, 4 and 2. All four are on the staircase.','The shuffle 3412 needs row 4 in column 2. That box is outside.','Exactly 12 of the 24 shuffles fit this staircase.'],'How many boxes are outside the staircase?',['1','2','4'],1,(i,{rect,txt,label})=>{
 const p=i===1?[3,1,4,2]:i===2?[3,4,1,2]:[];
 for(let c=0;c<4;c++)for(let r=0;r<4;r++){const on=r<[3,3,4,4][c],one=p[c]===r+1;rect(88+c*37,4+r*37,34,34,one?on?teal:rust:on?'#b9c7d6':'#f4f7fa');if(one)txt(105+c*37,21+r*37,1,white,17)}
 label(['Heights 3, 3, 4, 4','3142 fits','3412 does not fit','12 of 24 fit'][i]);
});
scene('hooks','Choose what goes down',['A hook has one long row and one column. The corner box must hold 1.','We have 1, 1, 2, 2, 3, 3, 3, 4. Choose two different numbers from 2, 3 and 4 for the column.','Choose 2 and 4. Everything else goes along the row in order.','The choices are 2 and 3, 2 and 4, 3 and 4. So there are three fillings.'],'How many ways are there to choose 2 numbers from 3?',['2','3','6'],1,(i,{rect,txt,label})=>{
 const row=i<2?[1,'','','','','']:i===2?[1,1,2,3,3,3]:[1,1,2,2,3,3],col=i<2?['','']:i===2?[2,4]:[3,4];
 row.forEach((v,j)=>{rect(48+j*38,14,35,35,j===0?teal:pale);txt(65.5+j*38,31.5,v,j===0?white:ink,17)});
 col.forEach((v,j)=>{rect(48,52+j*38,35,35,i===1?gold:plum);txt(65.5,69.5+j*38,v||'?',i===1?ink:white,17)});
 if(i===1)['2','3','4'].forEach((v,j)=>{rect(140+j*50,82,40,36,plum);txt(160+j*50,100,v,white,17)});
 label(['The hook (6, 1, 1)','Pick two of 2, 3, 4','One filling','3 fillings in all'][i]);
});
scene('shadow','A slanted stick',['A root sticks out from the flat space U.','Drop its tip straight down. The shadow is shorter than the stick.','At 30 degrees the squared shadow is three quarters of the squared stick.','Double it: 2 × 3/4 = 1.5. A stick outside U always gives less than 2.'],'Can the shadow be as long as the stick?',['Only if it lies flat','Always','Never, even if flat'],0,(i,{line,arrow,txt,label})=>{
 line(30,128,290,128,ink,2);txt(277,113,'U');
 if(i)arrow(60,128,216,128,plum);
 arrow(60,128,216,38,teal);
 if(i)line(216,42,216,126,rust,2);
 if(i>=2)txt(112,115,'30°',ink,14);
 label(['A root outside U','The shadow in U','shadow² ÷ stick² = 3/4','2 × 3/4 = 1.5'][i]);
});
scene('rotate','Rotate the marks',['The shuffle 2341 goes down at place 3. We also choose to mark place 4.','Move every mark on by one place. The marks 3, 4 become 4, 1. They belong to the shuffle 4123.','Again: 1, 2. They belong to 4312.','Again: 2, 3. They belong to 3421. One more turn brings us back to 3, 4, so four shuffles form a loop.'],'How many turns bring us back to the start?',['2','3','4'],2,(i,{node,line,txt,label})=>{
 const on=[[3,4],[4,1],[1,2],[2,3]][i],at=[[160,24],[224,76],[160,128],[96,76]];
 at.forEach((p,j)=>line(...p,...at[(j+1)%4],pale,4));
 at.forEach(([x,y],j)=>{const h=on.includes(j+1);node(x,y,j+1,h?teal:pale,19,h?white:ink)});
 txt(160,76,['2341','4123','4312','3421'][i],ink,18);
 label(['Marks 3, 4','Marks 4, 1','Marks 1, 2','Marks 2, 3'][i]);
});
scene('pairup','Pair neighbours',['The counts for the shuffles with one cycle of length 8 are 0, 1, 3, 4, 4, 3, 1, 0.','A pair is one from each of two neighbouring columns. Removing one pair empties the first column that had a count.','Remove two pairs from the next two columns, then two more pairs one step along.','Three more pairs finish the job. Nothing is left over, and no count ever went below zero.'],'How many pairs were used in all?',['4','8','16'],1,(i,{rect,txt,label})=>{
 const v=[[0,1,3,4,4,3,1,0],[0,0,2,4,4,3,1,0],[0,0,0,0,2,3,1,0],[0,0,0,0,0,0,0,0]][i],full=[0,1,3,4,4,3,1,0];
 full.forEach((f,j)=>{const x=20+j*36;for(let k=0;k<f;k++)rect(x,108-k*24,30,21,k<v[j]?teal:pale);txt(x+15,140,v[j],ink,14)});
 label(['1 + 3 + 4 + 4 + 3 + 1 = 16','One pair taken','Four more pairs','Every count is used up'][i]);
});
scene('stairs','Up a step or stay level',['There are seven positions. The set J holds positions 3, 5 and 6.','Go up one step at each position outside J. Positions 1 and 2 give heights 1 and 2.','Position 3 is in J, so stay level. Position 4 goes up. Positions 5 and 6 stay level.','Position 7 goes up to 4. Multiply the heights: 1 × 2 × 2 × 3 × 3 × 3 × 4 = 432.'],'What happens at position 5?',['Go up','Stay level','Go down'],1,(i,{rect,txt,label})=>{
 const h=[1,2,2,3,3,3,4],J=[3,5,6],show=[0,2,6,7][i];
 h.forEach((v,j)=>{const x=20+j*41,inJ=J.includes(j+1);if(j<show){rect(x,120-v*25,36,v*25,inJ?plum:teal);txt(x+18,108-v*25,v,ink,14)}txt(x+18,137,j+1,inJ?plum:ink,14)});
 label(['J = {3, 5, 6}','Outside J: go up','In J: stay level','1·2·2·3·3·3·4 = 432'][i]);
});
scene('bell','Group people, then rank the groups',['Three people A, B and C will be put into ranked groups.','Three groups of one: rank them in 3 × 2 × 1 = 6 ways.','Two groups: 3 ways to choose who is alone, and 2 ways to rank. That is 6.','One group holds everybody: 1 way. The total is 6 + 6 + 1 = 13.'],'How many ways use exactly two groups?',['3','6','13'],1,(i,{rect,txt,node,label})=>{
 const g=[[['A','B','C']],[['A'],['B'],['C']],[['A','B'],['C']],[['A','B','C']]][i];
 let x=160-g.reduce((s,a)=>s+a.length*40+18,-18)/2;
 g.forEach((a,k)=>{const w=a.length*40;if(i)rect(x,38,w,60,[teal,plum,ink][k]);a.forEach((v,j)=>node(x+20+j*40,68,v,i?white:teal,15,i?ink:white));if(i)txt(x+w/2,116,['1st','2nd','3rd'][k],ink,13);x+=w+18});
 label(['A, B, C','3! = 6 ways','3 × 2 = 6 ways','6 + 6 + 1 = 13'][i]);
});
const first=library[data.keys[0]];
window.visualLessons[data.id]={...first,next:data.keys,labels:data.keys.map(k=>library[k].title),
 link:' '+data.lead,art:i=>'<g transform="translate(20 18)">'+art(first,i)+'</g>'};
for(const key of data.keys){
 const item=library[key];
 window.paperScenes[key]={title:item.title,last:3,draw(i,g){
  g.svg.innerHTML=art(item,i);
  return item.steps[i];
 }};
}
})();
