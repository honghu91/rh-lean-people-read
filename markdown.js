"use strict";

const markdown = window.markdownit({ html: false });
markdown.use(window.texmath, { engine: window.katex, delimiters: ["dollars", "brackets", "gitlab"] });
const escapeHtml = markdown.utils.escapeHtml;

function renderMath(tex, display) {
  try {
    return window.katex.renderToString(tex, {
      displayMode: display, output: "htmlAndMathml", throwOnError: true,
      strict: "ignore", trust: false, maxExpand: 1000,
    });
  } catch (error) {
    return '<code class="math-error" title="' + escapeHtml(error.message) + '">' + escapeHtml(tex) + "</code>";
  }
}

markdown.renderer.rules.math_inline = (tokens, index) =>
  '<span class="math-inline">' + renderMath(tokens[index].content, false) + "</span>";

function renderBlockMath(tokens, index) {
  const { content, type, info } = tokens[index];
  const number = type === "math_block_eqno" && info ? "<span>(" + escapeHtml(info) + ")</span>" : "";
  return '<div class="math-block" tabindex="0">' + renderMath(content, true) + number + "</div>\n";
}

for (const rule of ["math_block", "math_block_eqno", "math_inline_double"]) {
  markdown.renderer.rules[rule] = renderBlockMath;
}
