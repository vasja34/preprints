"use strict";
(() => {
  const nav = document.querySelector(".rail");
  const links = [...nav.querySelectorAll("a")];
  const sections = links.map(link => document.getElementById(link.hash.slice(1)));
  if (!sections.every(Boolean)) throw Error("Missing reading destination");
  const toggle = nav.querySelector("button");
  toggle.hidden = false;
  function expand(isOpen) {
    nav.classList.toggle("expanded", isOpen);
    toggle.setAttribute("aria-expanded", isOpen);
    toggle.textContent = isOpen ? "Close" : "Labels";
  }
  toggle.onclick = () => expand(!nav.classList.contains("expanded"));
  document.addEventListener("keydown", event => {
    if (event.key === "Escape" && nav.classList.contains("expanded")) {
      expand(false);
      toggle.focus();
    }
  });
  document.addEventListener("pointerdown", event => {
    if (!nav.contains(event.target)) expand(false);
  });
  for (const link of links) link.addEventListener("click", () => expand(false));
  nav.addEventListener("focusout", event => {
    if (!nav.contains(event.relatedTarget)) expand(false);
  });
  function mark() {
    const readingLine = Math.min(140, innerHeight * 0.2);
    const requested = sections.findIndex(node => "#" + node.id === location.hash);
    const bounds = sections.map(node => node.getBoundingClientRect());
    let index = Math.max(0, bounds.findLastIndex(rect => rect.top <= readingLine));
    if (scrollY + innerHeight >= document.documentElement.scrollHeight - 2) {
      const target = bounds[requested];
      index = target && target.top >= -1 && target.top < innerHeight ? requested : sections.length - 1;
    }
    links.forEach((link, i) => {
      if (index === i) link.setAttribute("aria-current", "location");
      else link.removeAttribute("aria-current");
    });
  }
  for (const event of ["scroll", "resize", "pageshow", "hashchange"]) window.addEventListener(event, mark, {passive:true});
  document.addEventListener("toggle", mark, true);
  new ResizeObserver(mark).observe(document.querySelector("main"));
  mark();
})();

// A guide link can be reached by scrolling from a URL with no fragment.
// Restore the corresponding keyboard position on Back. Leave scroll to the browser.
(() => {
  const entries = Array.from(document.querySelectorAll('a[href="#rules"]'));
  entries.forEach((link, index) => link.addEventListener("click", event => {
    if (event.defaultPrevented || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    if (location.hash === "#rules") return;
    history.replaceState({...history.state, ruleOrigin:index}, "");
  }));
  addEventListener("hashchange", event => {
    if (location.hash === "#rules") {
      document.getElementById("rules")?.focus({preventScroll:true});
      return;
    }
    if (new URL(event.oldURL).hash !== "#rules") return;
    const origin = entries[history.state?.ruleOrigin];
    if (origin) origin.focus({preventScroll:true});
  });
})();
