/* Sets the formulas of a paper shown exactly as published. */
renderMathInElement(document.getElementById('paper'),{throwOnError:false,
  macros:{'\\le':'\\leqslant','\\ge':'\\geqslant'},
  delimiters:[{left:'\\[',right:'\\]',display:true},{left:'\\(',right:'\\)',display:false}]});
document.documentElement.dataset.ready='1';
