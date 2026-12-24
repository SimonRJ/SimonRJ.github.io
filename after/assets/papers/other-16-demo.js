'use strict';
window.paperExample = function(box){
  const fam=[0,1,3,5,7,15], sub=(a,b)=>(a&b)===a;
  const labels=['∅','{1}','{2}','{1,2}'],xy=[[136,143],[73,87],[199,87],[136,31]];
  const intervals=[];
  for(const a of fam)for(const b of fam)if(sub(a,b)){
    const low=fam.filter(x=>sub(x,a)).length,high=fam.filter(x=>sub(b,x)).length;
    const counts=[0,0,0,0],sets=[0,1,2,3].filter(i=>((b^a)>>i)&1);
    let n=0;
    function visit(i){if(counts[i])return;counts[i]=n;for(const j of sets)if(sub(i,j)||sub(j,i))visit(j)}
    for(const i of sets)if(!counts[i]){n++;visit(i)}
    intervals.push({a,b,low,high,n,counts,value:low*(2**n)*high});
  }
  box.innerHTML='<p class="demo-note">Explore the 20 intervals on two elements. The diagram shows all four subsets.</p><div class="demo-row"><button type="button">Previous</button><button type="button">Next</button></div><svg viewBox="0 0 272 174" role="img" aria-label="Subsets in inclusion order"></svg><output aria-live="polite"></output><p class="demo-note">Navy belongs to both families. White belongs to neither. Each teal or gold component gets one independent choice.</p>';
  const buttons=box.querySelectorAll('button'),svg=box.querySelector('svg'),out=box.querySelector('output');
  const total=intervals.reduce((s,x)=>s+x.value,0);
  let index=intervals.findIndex(x=>x.a===1&&x.b===7);
  function draw(){
    const {a,low,high,n,counts,value}=intervals[index];
    svg.innerHTML='<path d="M136 31L73 87L136 143L199 87Z" fill="none" stroke="#8ba0a5" stroke-width="2"/>'+xy.map(([x,y],i)=>{
      const fixed=(a>>i)&1,fill=fixed?'#19304a':['white','#65d7c3','#f5c35a'][counts[i]];
      return '<rect x="'+(x-30)+'" y="'+(y-18)+'" width="60" height="36" rx="10" fill="'+fill+'" stroke="#19304a"/><text x="'+x+'" y="'+(y+5)+'" text-anchor="middle" font-size="15" fill="'+(fixed?'white':'#19304a')+'">'+labels[i]+'</text>';
    }).join('');
    out.innerHTML='Interval '+(index+1)+' of '+intervals.length+' · '+n+' free component'+(n===1?'':'s')+'<br>Lower × middle × upper<br><b>'+low+' × '+(2**n)+' × '+high+' = '+value+'</b><br>All intervals together give '+total+'.';
  }
  buttons[0].onclick=()=>{index=(index+intervals.length-1)%intervals.length;draw()};
  buttons[1].onclick=()=>{index=(index+1)%intervals.length;draw()};
  draw();
};
