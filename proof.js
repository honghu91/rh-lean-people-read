"use strict";

const article = document.getElementById("proof");
const status = document.getElementById("proof-status");
const contents = document.getElementById("proof-contents");
const outline = contents.querySelector("nav");
const contentsDisclosure = document.getElementById("proof-outline-disclosure");
const progress = document.getElementById("proof-progress");
const corpusStatus = document.getElementById("proof-progress-corpus");
const englishStatus = document.getElementById("proof-progress-english");
const progressSummary = document.getElementById("proof-progress-summary");
const progressSteps = document.getElementById("proof-progress-steps");
const narrow = matchMedia("(max-width: 880px)");
const progressLabels = new Map([
  ["pending", "待整理"],
  ["writing", "整理中"],
  ["drafted", "待核对"],
  ["checked", "已核对"],
]);
let latestProgress = "";

function sectionHash() {
  try {
    return decodeURIComponent(location.hash.slice(1));
  } catch {
    return "";
  }
}

function updateOutline() {
  const active = sectionHash();
  article.querySelector(".section-target")?.classList.remove("section-target");
  const target = document.getElementById(active);
  if (target && article.contains(target)) target.classList.add("section-target");
  for (const link of outline.children) {
    const current = link.dataset.section === active;
    if (current) link.setAttribute("aria-current", "location");
    else link.removeAttribute("aria-current");
  }
}

function buildOutline(originalHeadings) {
  const ids = new Set([...document.querySelectorAll("[id]")].map(element => element.id));
  const headings = [...article.querySelectorAll("h2, h3, h4")];
  if (originalHeadings && (headings.length !== originalHeadings.length ||
      headings.some((heading, index) => heading.tagName !== originalHeadings[index].tagName))) {
    throw new Error(site.t("英文目录与原文不一致。"));
  }
  for (const [index, heading] of headings.entries()) {
    const title = heading.textContent.trim();
    const sourceTitle = originalHeadings?.[index].textContent.trim() ?? title;
    const slug = sourceTitle.normalize("NFC").toLowerCase().replace(/[^\p{L}\p{M}\p{N}\s_-]/gu, "").replace(/\s+/g, "-")
      || "section-" + (index + 1);
    let id = slug;
    for (let suffix = 1; ids.has(id); suffix++) id = slug + "-" + suffix;
    ids.add(id);
    heading.id = id;
    if (heading.tagName === "H4") continue;
    const link = document.createElement("a");
    link.href = "#" + encodeURIComponent(id);
    link.dataset.section = id;
    link.dataset.sourceTitle = sourceTitle;
    link.classList.toggle("proof-subsection", heading.tagName === "H3");
    link.textContent = title;
    outline.append(link);
  }
  contents.hidden = outline.children.length === 0;
  updateOutline();
}

async function refreshProgress() {
  if (!site.isStatic && document.hidden) return;
  try {
    const response = await site.readProgress();
    if (!response.ok) return;
    const text = await response.text();
    if (text === latestProgress) return;
    const { title, steps, corpus, english } = JSON.parse(text);
    if (!steps?.length) {
      progress.hidden = true;
      latestProgress = text;
      return;
    }
    if (corpus) {
      const { checked, total } = corpus.totals;
      const percent = total ? (checked / total).toLocaleString(site.locale, {
        style: "percent", minimumFractionDigits: 2, maximumFractionDigits: 2,
      }) : "—";
      corpusStatus.textContent = site.t("中文声明已核对 {checked} / {total}（{percent}）", {
        checked: checked.toLocaleString(site.locale), total: total.toLocaleString(site.locale), percent,
      });
    }
    if (english) {
      const text = site.t("英文证明文档已核对 {checked} / {total}", {
        checked: english.checked.toLocaleString(site.locale), total: english.total.toLocaleString(site.locale),
      });
      const drafts = english.drafted ? " · " + site.t("另有 {count} 份英文草稿待核对", {
        count: english.drafted.toLocaleString(site.locale),
      }) : "";
      if (englishStatus.textContent !== text + drafts) englishStatus.textContent = text + drafts;
      englishStatus.hidden = false;
    }
    const checked = steps.filter(step => step.status === "checked").length;
    progressSummary.textContent = site.t("{title} · 已核对 {checked} / {total}", {
      title: site.t(title), checked, total: steps.length,
    });
    const sectionLinks = new Map([...outline.children].map(link => [link.dataset.sourceTitle, link.getAttribute("href")]));
    progressSteps.replaceChildren(...steps.map(step => {
      const item = document.createElement("li");
      const href = sectionLinks.get(step.title);
      const label = document.createElement(href ? "a" : "span");
      if (href) label.href = href;
      label.textContent = site.t(step.title);
      const state = document.createElement("span");
      state.className = "proof-progress-state";
      state.dataset.status = step.status;
      state.textContent = site.t(progressLabels.get(step.status) ?? "待整理");
      item.append(label, state);
      return item;
    }));
    latestProgress = text;
    progress.hidden = false;
  } catch {
    // Retain the last rendered progress while the file is being updated.
  }
}

async function pollProgress() {
  await refreshProgress();
  setTimeout(pollProgress, 4000);
}

document.querySelector(".proof-menu-link").addEventListener("click", () => {
  contentsDisclosure.open = true;
});
window.addEventListener("hashchange", updateOutline);

(async function loadProof() {
  try {
    const params = new URLSearchParams(location.search);
    if (site.isStatic && site.isPage("/") && params.has("file")) {
      location.replace(site.href("/" + location.search + location.hash));
      return;
    }
    const notes = site.isPage("/proof/notes");
    const file = notes ? params.get("file") : null;
    if (notes && !file) throw new Error(site.t("请选择一份证明文档。"));
    const responses = [site.readProof(file)];
    if (site.language === "en") responses.push(site.readProof(file, "zh"));
    const [response, original] = await Promise.all(responses);
    if (site.language === "en" && response.status === 404) throw new Error(site.t("英文版暂未发布。"));
    if (!response.ok || (original && !original.ok)) throw new Error(site.t("无法读取证明文档。请刷新页面重试。"));
    const [text, originalText] = await Promise.all([response.text(), original?.text()]);
    article.innerHTML = markdown.render(text);
    site.rebaseLinks(article);
    const reference = document.createElement("template");
    if (originalText) reference.innerHTML = markdown.render(originalText);
    buildOutline(original ? reference.content.querySelectorAll("h2, h3, h4") : null);
    contentsDisclosure.open = !narrow.matches || sectionHash() === contents.id;
    article.hidden = false;
    status.hidden = true;
    if (site.isStatic) {
      document.getElementById("proof-progress-heading").textContent = site.t("转换进度（发布快照）");
      void refreshProgress();
    } else {
      void pollProgress();
    }
    const title = article.querySelector("h1");
    if (title) document.title = title.textContent + " · GRH";
    if (location.hash) {
      requestAnimationFrame(() => document.getElementById(sectionHash())?.scrollIntoView({ block: "start" }));
    }
  } catch (error) {
    status.classList.add("error");
    status.textContent = error.message;
  }
})();
