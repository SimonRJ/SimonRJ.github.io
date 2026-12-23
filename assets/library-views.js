// One aggregate page-load counter for the public Combinatorics Library.
// Hits.sh counts a fresh badge request; do not poll it, as polling adds views.
// https://hits.sh/privacy/ — the badge service states it uses no cookies or IP tracking.
(() => {
  'use strict';
  if (window.top !== window.self || location.hostname !== 'simonrj.github.io') return;

  function mount() {
    if (document.getElementById('library-view-counter')) return;
    const badge = document.createElement('a');
    badge.id = 'library-view-counter';
    badge.href = 'https://hits.sh/simonrj.github.io/combinatorics-library-views/';
    badge.target = '_blank';
    badge.rel = 'noopener noreferrer';
    badge.title = 'Approximate total site page views since installation. Open view statistics.';
    badge.setAttribute('aria-label', 'Site page views since counter installation — open view statistics');
    Object.assign(badge.style, {
      position: 'fixed',
      right: 'max(12px, env(safe-area-inset-right))',
      bottom: 'max(12px, env(safe-area-inset-bottom))',
      zIndex: '3',
      display: 'none',
      padding: '0',
      lineHeight: '0',
      borderRadius: '4px',
      boxShadow: '0 2px 8px rgba(25,44,67,.12)',
      background: '#fcfcf8'
    });
    const image = document.createElement('img');
    image.alt = 'Total site views';
    image.referrerPolicy = 'no-referrer';
    image.decoding = 'async';
    Object.assign(image.style, { display: 'block', height: '22px', width: 'auto', maxWidth: '180px', borderRadius: '4px' });
    image.onload = () => { badge.style.display = 'block'; };
    image.onerror = () => { badge.remove(); };
    badge.append(image);
    document.body.append(badge);
    // A single common URL, independent of the current page, so totals are site-wide.
    image.src = 'https://hits.sh/simonrj.github.io/combinatorics-library-views.svg?view=total&style=flat&label=Site%20views&labelColor=293c4e&color=08665a';
  }

  // Only count a user-visible document, not a speculative prerender or embedded paper.
  function ready() {
    if (document.visibilityState === 'hidden') {
      const show = () => {
        if (document.visibilityState === 'visible') {
          document.removeEventListener('visibilitychange', show);
          mount();
        }
      };
      document.addEventListener('visibilitychange', show);
    } else {
      mount();
    }
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', ready, { once: true });
  else ready();
})();
