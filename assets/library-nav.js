// Shared primary navigation. Real document URLs also work without the router.
// Match problem numbers independently of years and identifiers in citations.
window.libraryProblemId = query => {
  const match = query.trim().match(/^(opac|stanley|other|ss)[\s#_\u2010-\u2015-]*(\d{1,3})$/i);
  if (!match || +match[2] === 0) return null;
  const collection = match[1].toLowerCase();
  return collection + '-' + String(+match[2]).padStart(collection === 'opac' ? 3 : 2, '0');
};

// A title like "over F_q" shows a small low q on the page, and plain Fq where only plain text fits.
window.titleHtml = t => t.replace(/[&<>]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;'})[c]).replace(/\b([A-Z])_(\w)\b/g, '$1<sub>$2</sub>');
window.titleText = t => t.replace(/\b([A-Z])_(\w)\b/g, '$1$2');

// The first problem in the list, with the list open. check_library.py compares it with the list.
window.firstProblem = '../problems/ss-01.html#list';
// The first explained paper, beside the same list. paper_pages.py compares it with the list.
window.firstPaper = '../read/opac-001.html#list';

(() => {
  const bar = document.getElementById('library-header');
  if (!bar) return;
  bar.innerHTML = `<div class="library-inner">
    <a class="wordmark" href="/"><img src="../assets/logo.svg" alt="Combinatorics Library" width="217" height="40"></a>
    <nav id="library-menu" aria-label="Library">
      <a href="/" data-section="home">Overview</a>
      <a href="${window.firstProblem}" data-section="problems">Problems</a>
      <a href="../lean/" data-section="lean">Lean projects</a>
      <a href="${window.firstPaper}" data-section="papers">Explained Papers</a>
      <a href="../simons-six/" data-section="six">Simon’s Six</a>
      <a href="/#guide" data-section="guide">Guide</a>
    </nav>
    <a class="repository" href="https://github.com/SimonRJ/SimonRJ.github.io" aria-label="Website source on GitHub">GitHub <span aria-hidden="true">↗</span></a>
    <button id="library-toggle" type="button" aria-controls="library-menu" aria-expanded="false">Menu <span aria-hidden="true"></span></button>
  </div>`;
  const rights = document.createElement('a');
  rights.href = '../rights/';
  rights.textContent = 'Rights & credits';
  rights.style.cssText = 'display:block;width:fit-content;margin:20px auto 48px;color:#08665a;font:13px system-ui';
  const privacy = document.createElement('a');
  privacy.href = '../privacy/';
  privacy.textContent = 'Privacy';
  const links = document.createElement('footer');
  links.style.cssText = rights.style.cssText;
  rights.style.cssText = privacy.style.cssText = 'color:inherit';
  const more = [['../updates/', 'Research updates'], ['../feed.xml', 'RSS feed']].map(([href, text]) => {
    const a = document.createElement('a');
    a.href = href; a.textContent = text; a.style.color = 'inherit';
    return a;
  });
  links.append(more[0], ' · ', more[1], ' · ', rights, ' · ', privacy);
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
