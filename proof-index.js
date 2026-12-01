"use strict";

const form = document.getElementById("proof-index-controls");
const counts = document.getElementById("proof-index-counts");
const status = document.getElementById("proof-index-status");
const results = document.getElementById("proof-index-results");
const pageLabel = document.getElementById("proof-index-page");
const previous = document.getElementById("proof-index-previous");
const next = document.getElementById("proof-index-next");
const states = { checked: "已核对", pending: "待整理或排查", placeholder: "占位陈述" };
let page = 1;
let version = 0;
let activeParams;
let latestResponse = "";

function link(text, href) {
  const anchor = document.createElement("a");
  anchor.textContent = site.t(text);
  anchor.href = site.href(href);
  return anchor;
}

function itemView(item) {
  const row = document.createElement("li");
  row.dataset.state = item.status;
  const name = document.createElement("strong");
  const lineLabel = " L" + item.line;
  const generatedName = item.kind + lineLabel;
  name.textContent = item.name === generatedName || item.name.endsWith("." + generatedName)
    ? item.name.slice(0, -generatedName.length) + site.t(item.kind) + lineLabel
    : item.name;
  const meta = document.createElement("span");
  meta.textContent = site.t(item.kind) + " · " + site.t(states[item.status]) + " · " + item.file + " · L" + item.line;
  const controls = document.createElement("div");
  const search = new URLSearchParams({ file: item.file, view: "source", end: item.endLine });
  if (item.proof) controls.append(link("自然语言证明", item.proof));
  controls.append(link("Lean 源码", "/lean?" + search + "#L" + item.line));
  row.append(name, meta, controls);
  return row;
}

async function load(refresh = false) {
  if (refresh && (!activeParams || document.hidden)) return;
  if (!refresh) {
    activeParams = new URLSearchParams(new FormData(form));
    activeParams.set("page", page);
    history.replaceState(null, "", "?" + site.addLanguage(new URLSearchParams(activeParams)));
    latestResponse = "";
    status.textContent = site.t("正在加载…");
  }
  const request = ++version;
  try {
    const data = await site.api("proofs", activeParams);
    if (request !== version) return;
    const content = site.isStatic ? "" : JSON.stringify(data);
    if (refresh && content === latestResponse) return;
    const { proof, instance, other } = data.counts.categories;
    const totals = data.counts.totals;
    const ratio = item => item.checked.toLocaleString(site.locale) + " / " + item.total.toLocaleString(site.locale);
    const percent = totals.total ? (totals.checked / totals.total).toLocaleString(site.locale, {
      style: "percent", minimumFractionDigits: 2, maximumFractionDigits: 2,
    }) : "—";
    counts.textContent = site.t("全库已核对 {totals}（{percent}） · 命题证明 {proof} · 类型类实例 {instance} · 定义与其他声明 {other} · 占位陈述 {placeholders}", {
      totals: ratio(totals), percent, proof: ratio(proof), instance: ratio(instance),
      other: ratio(other), placeholders: data.counts.placeholders,
    });
    results.replaceChildren(...data.items.map(itemView));
    status.textContent = data.total
      ? site.t("{count} 条声明", { count: data.total.toLocaleString(site.locale) })
      : site.t("没有匹配的声明。");
    page = data.page;
    pageLabel.textContent = String(data.page) + " / " + data.pages;
    previous.disabled = data.page <= 1;
    next.disabled = data.page === data.pages;
    latestResponse = content;
  } catch (error) {
    if (request === version && !refresh) status.textContent = error.message;
  }
}

async function refreshProgress() {
  await load(true);
  setTimeout(refreshProgress, 4000);
}

const initial = new URLSearchParams(location.search);
for (const name of ["q", "category", "state"]) {
  const value = initial.get(name);
  if (value !== null) form.elements.namedItem(name).value = value;
}
const initialPage = Number(initial.get("page"));
if (Number.isSafeInteger(initialPage) && initialPage >= 1) page = initialPage;
form.addEventListener("submit", event => {
  event.preventDefault();
  page = 1;
  void load();
});
previous.addEventListener("click", () => { page--; void load(); });
next.addEventListener("click", () => { page++; void load(); });
if (site.isStatic) {
  document.getElementById("proof-index-refresh").textContent = site.t("进度随站点发布更新。");
  void load();
} else {
  void load().then(() => setTimeout(refreshProgress, 4000));
}
