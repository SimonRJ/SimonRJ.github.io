/* Adapt the per-paper examples to the library's original interactive reader. */
'use strict';
window.PAPER = JSON.parse(document.getElementById('paper-data').textContent);
window.READER_VIZ = [function (viz) {
  viz.example = function (box) {
    box.classList.add('demo');
    window.paperExample(box);
  };
}];

// The reader replaces the panel on every step. Attach phone controls to each new heading.
(() => {
  const panel = document.getElementById('panel');
  const inner = document.getElementById('panelIn');
  const addExpand = () => {
    const hide = inner.querySelector('#pmin');
    if (!hide || inner.querySelector('.p-expand')) return;
    const expand = document.createElement('button');
    expand.type = 'button';
    expand.className = 'p-expand';
    const label = () => {
      const full = panel.classList.contains('expanded');
      expand.textContent = full ? 'Reduce' : 'Expand';
      expand.setAttribute('aria-pressed',String(full));
    };
    label();
    expand.onclick = () => {panel.classList.toggle('expanded');label()};
    hide.addEventListener('click', () => {
      panel.scrollTop = 0;
      panel.classList.remove('expanded');
      label();
    });
    hide.before(expand);
  };
  new MutationObserver(addExpand).observe(inner,{childList:true});
})();
