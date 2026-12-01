"use strict";

const byId = id => document.getElementById(id);
const tree = byId("tree");
const paper = byId("paper");
const sourceCode = byId("source-code");
const outline = byId("outline");
const readerStatus = byId("reader-status");
const query = byId("query");
const results = byId("search-results");
const reroot = byId("reroot");
const direction = byId("direction");
const { api, t } = site;
const documents = new Map();
const openWalkthroughSteps = new Map();
let project;
let selectedDocument;
let selectedLine = null;
let selectedEndLine = null;
let displayedSourceFile = "";
let preferredDisplay = "markdown";
let treeScope = "file";
let treeRoot = null;
let documentVersion = 0;
let treeVersion = 0;
let searchVersion = 0;
let searchTimer;

function element(tag, className, text) {
  const item = document.createElement(tag);
  if (className) item.className = className;
  if (text) item.textContent = text;
  return item;
}

function locationFor(file, line, view, endLine) {
  const params = new URLSearchParams({ file });
  if (view === "source") {
    params.set("view", "source");
    if (endLine > line) params.set("end", endLine);
  }
  return site.href("/lean?" + params + (line ? "#L" + line : ""));
}

function localLink(node, className, root, view, endLine) {
  const link = element("a", className);
  link.href = locationFor(node.file, node.line, view, endLine);
  link.dataset.file = node.file;
  if (node.line) link.dataset.line = node.line;
  if (root) link.dataset.root = "true";
  if (view) link.dataset.view = view;
  if (endLine) link.dataset.endLine = endLine;
  return link;
}

function readLocation() {
  const params = new URLSearchParams(location.search);
  const file = params.get("file") ?? project.entry;
  const line = Number(/^#L([1-9]\d*)$/.exec(location.hash)?.[1]) || null;
  const view = params.get("view") === "source" ? "source" : "markdown";
  return { file, line, view, endLine: Number(params.get("end")) || null };
}

function treeQuery(node, activeDirection) {
  const params = { file: node.file, direction: activeDirection };
  if (node.line) params.line = node.line;
  return api("tree", params);
}

function currentRoot() {
  if (!selectedDocument) return null;
  if (treeScope === "file") return { file: selectedDocument.file, line: null };
  const declaration = selectedDocument.declarations.find(item => item.line === selectedLine) ??
    selectedDocument.declarations[0];
  return declaration ? { file: declaration.file, line: declaration.line } : null;
}

function markSelection() {
  for (const [container, location] of [[tree, "page"], [outline, "location"]]) {
    for (const link of container.querySelectorAll("a[data-file]")) {
      const current = link.dataset.file === selectedDocument?.file &&
        (Number(link.dataset.line) || null) === (container === tree && treeScope === "file" ? null : selectedLine);
      if (current) link.setAttribute("aria-current", location);
      else link.removeAttribute("aria-current");
    }
  }
  const target = currentRoot();
  reroot.hidden = !target || !treeRoot || (treeRoot.file === target.file && treeRoot.line === target.line);
}

function branch(node, ancestors, context, initialChildren) {
  const item = element("li");
  const row = element("div", "tree-row");
  const repeated = ancestors.has(node.id);
  const expandable = node.children > 0 && !repeated;
  let toggle;
  if (expandable) {
    toggle = element("button", "tree-toggle", "+");
    toggle.type = "button";
    toggle.setAttribute("aria-expanded", "false");
    toggle.setAttribute("aria-label", t("展开 {name}", { name: node.label }));
  } else {
    toggle = element("span", "tree-toggle placeholder");
    toggle.setAttribute("aria-hidden", "true");
  }

  const label = node.file ? localLink(node, "tree-label")
    : element(node.url ? "a" : "span", "tree-label");
  if (node.url) {
    label.href = node.url;
    label.target = "_blank";
    label.rel = "noreferrer";
  }
  const hint = repeated ? t("已在此路径出现")
    : node.type === "external" ? t(node.kind ?? "外部模块")
    : node.line ? node.file + " · L" + node.line : node.file;
  label.append(element("strong", "", node.label), element("small", "", hint));
  if (node.relation) {
    label.title = t(node.relation.region) + " · " + t("第 {line} 行", { line: node.relation.line });
    if (node.relation.uses) {
      const uses = node.relation.uses.map(use => t(use.region)).join(site.language === "en" ? ", " : "、");
      label.lastElementChild.prepend(uses + " · ");
    }
  }
  row.append(toggle, label);
  item.append(row);
  if (!expandable) return { item };

  const children = element("ul", "children");
  children.hidden = true;
  item.append(children);
  const path = new Set(ancestors).add(node.id);
  let loaded = false;
  let loading = false;
  function fill(nodes) {
    children.replaceChildren(...nodes.map(child => branch(child, path, context).item));
    loaded = true;
    markSelection();
  }
  async function open(expand) {
    toggle.textContent = expand ? "−" : "+";
    toggle.setAttribute("aria-expanded", String(expand));
    toggle.setAttribute("aria-label", t(expand ? "收起 {name}" : "展开 {name}", { name: node.label }));
    children.hidden = !expand;
    if (!expand || loaded || loading) return;
    if (initialChildren) {
      fill(initialChildren);
      return;
    }
    loading = true;
    children.replaceChildren(element("li", "tree-message", t("正在读取引用…")));
    try {
      const data = await treeQuery(node, context.direction);
      if (context.version === treeVersion) fill(data.children);
    } catch (error) {
      if (context.version === treeVersion) children.replaceChildren(element("li", "tree-message error", error.message));
    } finally {
      loading = false;
    }
  }
  toggle.addEventListener("click", () => void open(children.hidden));
  return { item, open };
}

async function paintTree() {
  const version = ++treeVersion;
  const activeDirection = direction.value;
  for (const button of document.querySelectorAll("[data-scope]")) {
    button.setAttribute("aria-pressed", String(button.dataset.scope === treeScope));
  }
  byId("tree-note").hidden = treeScope !== "declaration";
  markSelection();
  if (!treeRoot) {
    tree.replaceChildren(element("p", "tree-message", t("此文件没有已索引的声明。")));
    return;
  }
  tree.replaceChildren(element("p", "tree-message", t("正在读取引用…")));
  try {
    const data = await treeQuery(treeRoot, activeDirection);
    if (version !== treeVersion) return;
    const list = element("ul");
    const rootBranch = branch(data.root, new Set(), { version, direction: activeDirection }, data.children);
    list.append(rootBranch.item);
    tree.replaceChildren(list);
    if (rootBranch.open) {
      void rootBranch.open(true);
      if (treeScope === "file" && activeDirection === "outgoing" && data.children.length === 1) {
        rootBranch.item.querySelector(".children .tree-toggle:not(.placeholder)")?.click();
      }
    } else {
      tree.append(element("p", "tree-message", t(activeDirection === "incoming" ? "暂无已索引的被引用记录。" : "暂无已索引的引用。")));
    }
    markSelection();
  } catch (error) {
    if (version === treeVersion) tree.replaceChildren(element("p", "tree-message error", error.message));
  }
}

function setTreeRoot() {
  treeRoot = currentRoot();
  void paintTree();
}

function labelDocument(data) {
  const location = byId("breadcrumb");
  const slash = data.file.lastIndexOf("/");
  location.replaceChildren(document.createTextNode(slash < 0 ? "" : data.file.slice(0, slash + 1)),
    element("strong", "", data.file.slice(slash + 1)));
  document.title = data.label + " · " + t("Lean 引用浏览器");
}

function guideLink(target, text = target.label) {
  if (target.proof) {
    const link = element("a", "", text);
    link.href = site.href(target.proof);
    return link;
  }
  if (target.url) {
    const source = /^https:\/\/github\.com\/leanprover-community\/mathlib4\/blob\/[^#?]+\.lean(?:[?#]|$)/.test(target.url);
    const link = element("a", "", source ? t("Mathlib 源码") + " · " + text : text);
    link.href = target.url;
    link.target = "_blank";
    link.rel = "noreferrer";
    return link;
  }
  const link = localLink(target, "", true, target.guided ? "markdown" : "source");
  link.textContent = target.guided ? text : t("Lean 源码") + " · " + text;
  return link;
}

function guideText(text) {
  const block = element("div", "guide-text");
  block.innerHTML = markdown.render(text);
  site.rebaseLinks(block);
  return block;
}

function linkedSteps(steps) {
  const list = element("ul", "guide-steps");
  for (const { target, role, text } of steps) {
    const item = element("li");
    item.append(element("span", "step-role", t(role)), guideLink(target));
    if (text) item.append(guideText(text));
    list.append(item);
  }
  return list;
}

function renderWalkthrough(node, steps) {
  const section = element("section", "walkthrough");
  section.append(element("h3", "", t(node.kind === "定义" ? "逐项展开定义" : "逐步推导")));
  const list = element("ol", "walkthrough-list");
  const openSteps = openWalkthroughSteps.get(node.id) ?? new Set([0]);
  openWalkthroughSteps.set(node.id, openSteps);
  for (const [index, step] of steps.entries()) {
    const row = element("li");
    const details = element("details", "walkthrough-step");
    details.open = openSteps.has(index);
    details.addEventListener("toggle", () => {
      if (details.open) openSteps.add(index);
      else openSteps.delete(index);
    });
    details.append(element("summary", "", step.title));
    const body = element("div", "walkthrough-body");
    const reasoning = element("dl", "walkthrough-reasoning");
    for (const [label, value] of [["前提", step.premises], ["推导", step.derivation], ["结论", step.conclusion]]) {
      const detail = element("dd");
      detail.append(guideText(value));
      reasoning.append(element("dt", "", t(label)), detail);
    }
    const links = element("div", "walkthrough-links");
    for (const { label, target } of step.links) links.append(guideLink(target, label));
    const [start, end] = step.lines;
    const source = localLink({ file: node.file, line: start }, "walkthrough-source", false, "source", end);
    source.textContent = t("Lean 源码") + " · L" + start + (end > start ? "–" + end : "");
    links.append(source);
    body.append(reasoning, links);
    details.append(body);
    row.append(details);
    list.append(row);
  }
  section.append(list);
  return section;
}

function renderGuide(container, node, { statement, proof }) {
  const content = document.createDocumentFragment();
  const isDefinition = node.kind === "定义" || node.kind === "缩写定义";
  const walkthrough = proof.walkthrough ?? [];
  if (statement.typeName || statement.text || statement.references.length) {
    content.append(element("h3", "", t(isDefinition ? "定义是什么" : "命题是什么")));
    if (statement.text) {
      content.append(guideText(statement.text));
    } else if (statement.typeName) {
      const type = element("p", "guide-type");
      type.append(element("code", "", statement.typeName));
      content.append(type);
    }
    const definitions = element("div", "definition-links");
    if (statement.equivalent) {
      definitions.append(guideLink(statement.equivalent, t("项目中的同一命题") + " · " + statement.equivalent.label));
    }
    if (statement.definition) {
      const { definition } = statement;
      definitions.append(guideLink(definition, definition.url ? definition.label : t("跳到定义") + " · " + definition.label));
    }
    if (definitions.childNodes.length) content.append(definitions);
    if (statement.references.length) {
      const references = element("div", "statement-references");
      references.append(element("span", "", t("陈述中引用")));
      for (const reference of statement.references) references.append(guideLink(reference));
      content.append(references);
    }
  }

  if (!isDefinition) content.append(element("h3", "", t("证明用了什么")));
  if (proof.text) content.append(guideText(proof.text));
  if (proof.preview) {
    const raw = element("pre", "proof-term");
    raw.append(element("code", "", proof.preview));
    if (proof.preview.includes("\n") || proof.truncated) {
      const excerpt = element("details", "guide-disclosure");
      const excerptLabel = isDefinition ? "Lean 定义片段" : proof.truncated ? "Lean 证明片段" : "Lean 证明表达式";
      excerpt.append(element("summary", "", t(excerptLabel)), raw);
      content.append(excerpt);
    } else {
      content.append(raw);
    }
  }

  if (proof.highlighted.length) content.append(linkedSteps(proof.highlighted));
  if (walkthrough.length) content.append(renderWalkthrough(node, walkthrough));
  if (proof.references.length) {
    if (walkthrough.length || proof.highlighted.length || proof.references.length > 4) {
      const references = element("details", "guide-disclosure");
      references.append(element("summary", "", t("其他引用（{count}）", { count: proof.references.length })),
        linkedSteps(proof.references));
      content.append(references);
    } else {
      content.append(linkedSteps(proof.references));
    }
  }
  if (proof.application) content.append(linkedSteps([proof.application]));
  const source = localLink({ file: node.file, line: proof.line }, "guide-source-link", false, "source");
  source.textContent = t(isDefinition ? "查看定义源码" : "查看证明源码") + " · L" + proof.line;
  content.append(source);
  container.replaceChildren(content);
}

function addGuide(heading, node) {
  const panel = element("details", "proof-guide");
  panel.id = "guide-L" + node.line;
  const body = element("div", "guide-body");
  const label = node.kind === "定义" || node.kind === "缩写定义" ? "定义说明" : "定义与证明";
  panel.append(element("summary", "", t(label)), body);
  heading.after(panel);
  let complete = false;
  let loading = false;
  panel.addEventListener("toggle", async () => {
    if (!panel.open || complete || loading) return;
    loading = true;
    body.replaceChildren(element("p", "guide-status", t("正在读取定义和证明…")));
    try {
      const data = await api("explain", { file: node.file, line: node.line });
      if (!panel.isConnected) return;
      renderGuide(body, node, data);
      complete = true;
    } catch (error) {
      body.replaceChildren(element("p", "guide-status", error.message));
    } finally {
      loading = false;
    }
  });
}

function buildDocumentView(data) {
  paper.innerHTML = markdown.render(data.markdown);
  site.rebaseLinks(paper);
  // The batch export records each declaration's source line directly below its heading.
  let heading;
  for (const section of paper.children) {
    if (section.tagName === "H2") {
      heading = section;
      continue;
    }
    if (!heading || section.tagName !== "P") continue;
    const declarationLine = site.language === "en" ? /^Lean declaration \(line (\d+)\)$/ : /^Lean 声明（第 (\d+) 行）$/;
    const match = declarationLine.exec(section.textContent.trim());
    if (match) {
      heading.id = "L" + match[1];
      heading = null;
    }
  }
  for (const block of paper.querySelectorAll("pre")) block.tabIndex = 0;
  for (const node of data.declarations) {
    const declarationHeading = byId("L" + node.line);
    if (declarationHeading && (node.guided || node.kind === "定理" || node.kind === "引理")) {
      addGuide(declarationHeading, node);
    }
  }
  outline.replaceChildren(...data.declarations.map(node => {
    const link = localLink(node, "", true);
    link.textContent = node.label;
    link.title = t(node.kind) + " · " + t("第 {line} 行", { line: node.line });
    return link;
  }));
  byId("outline-count").textContent = data.declarations.length;
  outline.closest(".reader-grid").classList.toggle("wide", !data.declarations.length);
  labelDocument(data);
}

function buildSource(data) {
  if (displayedSourceFile === data.file) return;
  const fragment = document.createDocumentFragment();
  data.source.split(/\r?\n/).forEach((text, index) => {
    const number = index + 1;
    const row = element("span", "source-line");
    row.id = "source-L" + number;
    const link = localLink({ file: data.file, line: number }, "line-number");
    link.textContent = number;
    link.setAttribute("aria-label", t("第 {line} 行", { line: number }));
    row.append(link, document.createTextNode(text || " "));
    fragment.append(row);
  });
  sourceCode.replaceChildren(fragment);
  displayedSourceFile = data.file;
}

function showDisplay(move, fallBackToSource = true) {
  const anchor = selectedLine && byId("L" + selectedLine);
  const display = preferredDisplay === "source" || (fallBackToSource && selectedLine && !anchor)
    ? "source" : "markdown";
  if (display === "source") buildSource(selectedDocument);
  paper.hidden = display === "source";
  sourceCode.hidden = display !== "source";
  for (const button of byId("display-mode").querySelectorAll("button")) {
    button.setAttribute("aria-pressed", String(button.dataset.display === display));
  }
  const target = selectedLine && (display === "source" ? byId("source-L" + selectedLine) : anchor);
  for (const highlighted of document.querySelectorAll(".paper .target, .source-code .target")) {
    highlighted.classList.remove("target");
  }
  if (target) target.classList.add("target");
  for (const row of sourceCode.querySelectorAll(".source-range")) row.classList.remove("source-range");
  if (display === "source" && target && selectedEndLine > selectedLine) {
    const last = Math.min(selectedEndLine, sourceCode.children.length);
    for (let line = selectedLine; line <= last; line++) {
      sourceCode.children[line - 1].classList.add("source-range");
    }
  }
  if (move) {
    requestAnimationFrame(() => {
      if (target) target.scrollIntoView({ block: "start" });
      else window.scrollTo(0, 0);
    });
  }
}

async function openDocument(file, line, { root = false, record = false, switchPanel = false, view, endLine } = {}) {
  const version = ++documentVersion;
  const changed = selectedDocument?.file !== file;
  if (view) preferredDisplay = view;
  const rangeEnd = Number.isSafeInteger(endLine) && line && endLine > line ? endLine : null;
  const destination = locationFor(file, line, preferredDisplay, rangeEnd);
  if (record && location.pathname + location.search + location.hash !== destination) {
    history.pushState(null, "", destination);
  }
  if (changed) {
    readerStatus.hidden = false;
    readerStatus.classList.remove("error");
    readerStatus.textContent = t("正在加载文档…");
    paper.hidden = sourceCode.hidden = true;
    byId("outline-panel").hidden = true;
    byId("display-mode").hidden = true;
  }
  try {
    const data = documents.get(file) ?? await api("document", { file });
    if (version !== documentVersion) return;
    documents.set(file, data);
    selectedDocument = data;
    selectedLine = line;
    selectedEndLine = rangeEnd;
    if (changed) buildDocumentView(data);
    byId("outline-panel").hidden = !data.declarations.length;
    readerStatus.hidden = true;
    byId("display-mode").hidden = false;
    if (switchPanel && matchMedia("(max-width: 830px)").matches) byId("reference-panel").open = false;
    const guideLine = line ?? (file === project?.entry ? data.declarations[0]?.line : null);
    const guide = byId("guide-L" + guideLine);
    if (guide && preferredDisplay === "markdown") guide.open = true;
    showDisplay(true);
    if (root || !treeRoot) {
      treeScope = data.declarations.some(item => item.line === line) ? "declaration" : "file";
      setTreeRoot();
    } else {
      markSelection();
    }
  } catch (error) {
    if (version !== documentVersion) return;
    readerStatus.hidden = false;
    readerStatus.classList.add("error");
    readerStatus.textContent = error.message;
    byId("display-mode").hidden = true;
  }
}

function showSearch(content) {
  results.replaceChildren(...content);
  results.hidden = !content.length;
  query.setAttribute("aria-expanded", String(content.length > 0));
}

function closeSearch() {
  searchVersion++;
  clearTimeout(searchTimer);
  showSearch([]);
}

function updateSearch() {
  const version = ++searchVersion;
  clearTimeout(searchTimer);
  const text = query.value.trim();
  if (!text) {
    showSearch([]);
    return;
  }
  searchTimer = setTimeout(async () => {
    try {
      const data = await api("search", { q: text });
      if (version !== searchVersion) return;
      const links = data.map(node => {
        const link = localLink(node, "", true);
        link.append(element("strong", "", node.fullName ?? node.label), element("small", "",
          node.file + (node.line ? " · L" + node.line : "")));
        return link;
      });
      showSearch(links.length ? links : [element("p", "", t("没有匹配的文件或声明。"))]);
    } catch (error) {
      if (version === searchVersion) showSearch([element("p", "", error.message)]);
    }
  }, 100);
}

document.addEventListener("click", event => {
  const link = event.target.closest("a[data-file]");
  if (link && event.button === 0 && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
    event.preventDefault();
    const root = link.dataset.root === "true";
    const sourceLink = link.classList.contains("line-number");
    const searchLink = results.contains(link);
    closeSearch();
    if (searchLink) query.value = "";
    void openDocument(link.dataset.file, Number(link.dataset.line) || null, {
      root, record: true, switchPanel: tree.contains(link),
      view: link.dataset.view ?? (sourceLink ? "source" : "markdown"),
      endLine: Number(link.dataset.endLine) || null,
    });
    return;
  }
  if (!event.target.closest(".search-box")) closeSearch();
});

for (const button of document.querySelectorAll("[data-scope]")) {
  button.addEventListener("click", () => {
    treeScope = button.dataset.scope;
    setTreeRoot();
  });
}
for (const button of document.querySelectorAll("[data-display]")) {
  button.addEventListener("click", () => {
    preferredDisplay = button.dataset.display;
    if (selectedDocument) {
      history.replaceState(null, "", locationFor(selectedDocument.file, selectedLine, preferredDisplay, selectedEndLine));
      showDisplay(true, false);
    }
  });
}
reroot.addEventListener("click", setTreeRoot);
direction.addEventListener("change", () => void paintTree());
query.addEventListener("input", updateSearch);
query.addEventListener("focus", updateSearch);
query.addEventListener("keydown", event => {
  if (event.key === "Escape") closeSearch();
  if (event.key === "Enter") results.querySelector("a")?.click();
  if (event.key === "ArrowDown") results.querySelector("a")?.focus();
});
document.addEventListener("keydown", event => {
  if ((event.metaKey || event.ctrlKey) && event.key.toLowerCase() === "k") {
    event.preventDefault();
    query.focus();
    query.select();
  }
});
window.addEventListener("popstate", () => {
  if (!project) return;
  const { file, line, view, endLine } = readLocation();
  void openDocument(file, line, { root: true, view, endLine });
});
byId("home").addEventListener("click", event => {
  if (!project || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
  event.preventDefault();
  preferredDisplay = "markdown";
  void openDocument(project.entry, null, { root: true, record: true });
});

(async function start() {
  try {
    project = await api("project");
    byId("project-name").textContent = project.name;
    byId("project-count").textContent = t("{count} 个文件", { count: project.modules.toLocaleString(site.locale) });
    if (matchMedia("(max-width: 1220px)").matches) byId("outline-details").open = false;
    const { file, line, view, endLine } = readLocation();
    await openDocument(file, line, { root: true, view, endLine });
  } catch (error) {
    readerStatus.classList.add("error");
    readerStatus.textContent = error.message;
  }
})();
