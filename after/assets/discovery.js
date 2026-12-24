document.addEventListener('DOMContentLoaded',()=>{
  const button=document.querySelector('#copy-bib');
  if(button && navigator.clipboard){
    button.hidden=false;
    button.onclick=async()=>{
      const bib=document.querySelector('#bib');
      try{await navigator.clipboard.writeText(bib.textContent);button.textContent='Copied'}
      catch{window.getSelection().selectAllChildren(bib);button.textContent='Text selected — copy manually'}
    };
  }
});
