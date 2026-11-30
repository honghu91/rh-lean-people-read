"use strict";

const projectQueries = (() => {
  function buildSearchIndex(nodes) {
    return nodes.map(node => ({
      node,
      label: node.label.toLowerCase(),
      short: node.label.split(".").at(-1).toLowerCase(),
      file: node.file.toLowerCase(),
      full: (node.fullName ?? node.label).toLowerCase(),
    }));
  }

  function search(index, query) {
    const text = query.trim().toLowerCase();
    const words = text.split(/\s+/).filter(Boolean);
    if (!words.length) return [];
    const results = [];
    for (const { node, label, full, short, file } of index) {
      if (!words.every(word => full.includes(word) || file.includes(word))) continue;
      const score = text === full || text === file ? 0
        : text === short || text === label ? 1
        : label.startsWith(text) || short.startsWith(text) ? 2
        : full.includes(text) ? 3 : 4;
      results.push({ node, score });
    }
    return results.sort((a, b) => a.score - b.score || a.node.label.length - b.node.label.length ||
      a.node.file.localeCompare(b.node.file)).slice(0, 28).map(({ node }) => node);
  }

  function proofParameters(params) {
    const category = params.get("category") ?? "all";
    const state = params.get("state") ?? "all";
    const page = Number(params.get("page") ?? "1");
    if (!["all", "proof", "instance", "other"].includes(category) ||
        !["all", "checked", "pending", "placeholder"].includes(state) ||
        !Number.isSafeInteger(page) || page < 1) return null;
    return { query: (params.get("q") ?? "").slice(0, 200), category, state, page };
  }

  function listProofs({ items, counts }, { query, category, state, page }) {
    const pageSize = 50;
    const terms = query.trim().toLowerCase().split(/\s+/).filter(Boolean);
    const matching = items.filter(entry => {
      if (category !== "all" && category !== entry.category) return false;
      if (state !== "all" && state !== entry.status) return false;
      const text = (entry.name + " " + entry.file).toLowerCase();
      return terms.every(term => text.includes(term));
    });
    const pages = Math.max(1, Math.ceil(matching.length / pageSize));
    const current = Math.min(page, pages);
    const start = (current - 1) * pageSize;
    return { page: current, pages, total: matching.length, counts, items: matching.slice(start, start + pageSize) };
  }

  return { buildSearchIndex, search, proofParameters, listProofs };
})();

if (typeof module === "object" && module.exports) module.exports = projectQueries;
