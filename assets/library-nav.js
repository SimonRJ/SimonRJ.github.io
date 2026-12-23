// Shared, independent view-count badge (loaded once; no mathematical content is sent).
(() => {
  if (document.getElementById('library-views-loader')) return;
  const script = document.createElement('script');
  script.id = 'library-views-loader';
  script.src = '/assets/library-views.js?v=1';
  document.head.append(script);
})();

// Shared primary navigation. Real document URLs also work without the router.
// Match problem numbers independently of years and identifiers in citations.
window.libraryProblemId = query => {
  const match = query.trim().match(/^(opac|stanley|other)[\s#_\u2010-\u2015-]*(\d{1,3})$/i);
  if (!match || +match[2] === 0) return null;
  const collection = match[1].toLowerCase();
  return collection + '-' + String(+match[2]).padStart(collection === 'opac' ? 3 : 2, '0');
};

(() => {
  const bar = document.getElementById('library-header');
  if (!bar) return;
  bar.innerHTML = `<div class="library-inner">
    <a class="wordmark" href="/"><img src="/assets/mark.svg" alt="" width="34" height="34">Combinatorics Library</a>
    <nav id="library-menu" aria-label="Library">
      <a href="/" data-section="home">Overview</a>
      <a href="/problems/" data-section="problems">Problems</a>
      <a href="/lean/" data-section="lean">Lean projects</a>
      <a href="/publications/" data-section="publications">Publications</a>
      <a href="/simons-six/" data-section="six">Simon’s Six</a>
      <a href="/#guide" data-section="guide">Guide</a>
    </nav>
    <a class="repository" href="https://github.com/SimonRJ/SimonRJ.github.io" aria-label="Website source on GitHub">GitHub <span aria-hidden="true">↗</span></a>
    <button id="library-toggle" type="button" aria-controls="library-menu" aria-expanded="false">Menu <span aria-hidden="true"></span></button>
  </div>`;
  const rights = document.createElement('a');
  rights.href = '/rights/';
  rights.textContent = 'Rights & credits';
  rights.style.cssText = 'display:block;width:fit-content;margin:20px auto 48px;color:#08665a;font:13px system-ui';
  const privacy = document.createElement('a');
  privacy.href = '/privacy/';
  privacy.textContent = 'Privacy';
  const links = document.createElement('footer');
  links.style.cssText = rights.style.cssText;
  rights.style.cssText = privacy.style.cssText = 'color:inherit';
  links.append(rights, ' · ', privacy);
  document.body.append(links);
  const menu = bar.querySelector('nav'), btn = bar.querySelector('button');
  function open(state) {
    btn.setAttribute('aria-expanded', String(state));
    menu.classList.toggle('open', state);
  }
  btn.onclick = () => open(btn.getAttribute('aria-expanded') !== 'true');
  document.addEventListener('click', e => { if (!btn.contains(e.target)) open(false); });
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && menu.classList.contains('open')) { open(false); btn.focus(); }
  });
  bar.addEventListener('focusout', e => { if (!bar.contains(e.relatedTarget)) open(false); });
  window.setLibrarySection = section => {
    for (const a of menu.children) {
      if (a.dataset.section === section) a.setAttribute('aria-current','page');
      else a.removeAttribute('aria-current');
    }
    open(false);
  };
  window.setLibrarySection(document.body.dataset.view || 'home');
})();
