'use strict';
window.paperExample = function(box) {
  const orders=[];
  function permutations(prefix,rest){
    if(!rest.length) orders.push(prefix);
    for(const digit of rest) permutations(prefix+digit,rest.replace(digit,''));
  }
  permutations('','1234');
  function legal(order){
    const a=order.indexOf('1'),b=order.indexOf('2');
    const between=d=>(order.indexOf(d)-a)*(order.indexOf(d)-b)<0;
    return between('3')===between('4');
  }
  box.innerHTML='<div class="demo-row"><label>Layer order <select></select></label><button type="button">Rotate</button><button type="button">Next order</button></div><svg width="100%" viewBox="0 0 260 190" role="img"></svg><output aria-live="polite"></output><p class="demo-note"></p>';
  const [turn, next]=box.querySelectorAll('button'), pick=box.querySelector('select'), svg=box.querySelector('svg');
  for(const order of orders) pick.add(new Option(order,order));
  const count=orders.filter(legal).length;
  box.querySelector('.demo-note').textContent=count+' of 24 orders work. Rotate to move the top stamp to the bottom.';
  function draw(){
    const order=pick.value, ok=legal(order);
    const y=d=>26+46*order.indexOf(d);
    let drawing='';
    for(let j=1;j<=3;j++){
      const x=j===2?96:164, a=y(String(j)), b=y(String(j+1)), r=Math.abs(a-b)/2;
      drawing+='<path d="M'+x+' '+a+' A'+r+' '+r+' 0 0 '+Number((b>a)===(j!==2))+' '+x+' '+b+'" fill="none" stroke="'+(j===2?'#b47a12':ok?'#00695e':'#b2342d')+'" stroke-width="3"/>';
    }
    for(const d of order) drawing+='<rect x="93" y="'+(y(d)-15)+'" width="74" height="30" rx="4" fill="#f9f5e8" stroke="#25384d"/><text x="130" y="'+(y(d)+6)+'" text-anchor="middle" font-size="18" fill="#173349">'+d+'</text>';
    svg.innerHTML=drawing;
    const message=ok?'Legal fold. No creases cross.':'Impossible. The links 1–2 and 3–4 cross.';
    svg.setAttribute('aria-label','Order '+order+'. '+message);
    box.querySelector('output').textContent=message;
  }
  turn.onclick=()=>{pick.value=pick.value.slice(1)+pick.value[0];draw()};
  next.onclick=()=>{pick.selectedIndex=(pick.selectedIndex+1)%orders.length;draw()};
  pick.onchange=draw;
  pick.value='1324';draw();
};
