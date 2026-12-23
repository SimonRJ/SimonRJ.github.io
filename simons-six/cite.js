// Copy a citation. Without clipboard access, show and select the text instead.
document.querySelectorAll('[data-copy]').forEach(button=>{
  const label=button.textContent;let timer;
  button.hidden=false;
  button.setAttribute('aria-live','polite');
  button.onclick=async()=>{
    const source=document.getElementById(button.dataset.copy);
    try{await navigator.clipboard.writeText(source.textContent);button.textContent='Copied'}
    catch{source.hidden=false;getSelection().selectAllChildren(source);button.textContent='Selected for copying'}
    clearTimeout(timer);timer=setTimeout(()=>button.textContent=label,2500);
  };
});
