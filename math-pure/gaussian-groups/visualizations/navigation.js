"use strict";
(() => {
  const nav = document.querySelector(".rail");
  const links = [...nav.querySelectorAll("a")];
  const sections = links.map(link => document.getElementById(link.hash.slice(1)));
  if (!sections.every(Boolean)) throw Error("Missing reading destination");
  const toggle = nav.querySelector(".labels") || nav.querySelector("button");
  const mast = document.querySelector("header .mast, body.catalogue > header");
  if (mast) {
    function align() {
      const height = mast.getBoundingClientRect().height;
      if (height > 0) document.documentElement.style.setProperty("--mast-height", height + "px");
    }
    new ResizeObserver(align).observe(mast);
    align();
  }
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
  let current = -1;
  function mark() {
    const readingLine = Math.min(140, innerHeight * 0.2);
    const requested = sections.findIndex(node => "#" + node.id === location.hash);
    const bounds = sections.map(node => node.getBoundingClientRect());
    let index = Math.max(0, bounds.findLastIndex(rect => rect.top <= readingLine));
    if (scrollY + innerHeight >= document.documentElement.scrollHeight - 2) {
      const target = bounds[requested];
      index = target && target.top >= -1 && target.top < innerHeight ? requested : sections.length - 1;
    }
    if (index !== current && !nav.contains(document.activeElement)) {
      const item = links[index], panel = nav.getBoundingClientRect(), box = item.getBoundingClientRect();
      const inset = toggle.getBoundingClientRect().height ? toggle.getBoundingClientRect().height + 8 : 0;
      if (index === 0) nav.scrollTop = 0;
      else if (box.bottom > panel.bottom) nav.scrollTop += box.bottom - panel.bottom + 5;
      else if (box.top < panel.top + inset) nav.scrollTop += box.top - panel.top - inset - 5;
    }
    current = index;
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
