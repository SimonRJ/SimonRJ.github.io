// Explained papers beside the problem list (read/*.html). This runs in the head, before the paper is drawn.
// A paper has two columns on a wide screen, and its explanations open at the bottom on a narrow one.
// The style sheets and reader.js decide that from the width of the window. While the list stands beside the
// paper, the paper has less room, so the narrow layout starts at 1240px and not at 960px.
(function () {
  'use strict';
  const root = document.documentElement, broad = matchMedia('(min-width:961px)');
  // The Explained Papers tab ends in #list: show the list, also on a phone. workspace.js reads the state.
  if (location.hash === '#list') history.replaceState({ list: true }, '', location.pathname + location.search);
  const NARROW = '(max-width:959px)', BETWEEN = '(min-width:960px)and(max-width:1250px)';
  const rules = [];
  for (const sheet of document.styleSheets) {
    let all = [];
    try { all = sheet.cssRules; } catch (e) { continue; }
    for (const rule of all) {
      const text = rule.media ? rule.media.mediaText.replace(/\s/g, '') : '';
      if (text === NARROW) rules.push([rule.media, '(max-width: 959px)', '(max-width: 1239px)']);
      else if (text === BETWEEN) rules.push([rule.media, rule.media.mediaText, 'not all']);
    }
  }
  let beside = null;
  // Says whether the list is open. workspace.js calls it through page.js each time that changes.
  window.paperFrame = function (open) {
    const now = open && broad.matches, first = beside === null;
    if (now === beside) return;
    beside = now;
    root.classList.toggle('list-beside', now);
    window.paperNarrowBelow = now ? 1240 : 960;
    rules.forEach(([media, alone, shared]) => { media.mediaText = now ? shared : alone; });
    if (!first) dispatchEvent(new Event('resize'));
  };
  let hidden = false;
  try { hidden = localStorage.getItem('indexHidden') === '1'; } catch (e) { /* private mode */ }
  window.paperFrame(!!(history.state && history.state.list) || !hidden);
})();
