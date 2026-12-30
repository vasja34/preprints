// Leave touch devices, downloads and modified clicks to the browser.
(() => {
  const mobile = matchMedia('(pointer: coarse), (max-width: 760px)');
  const readerName = 'preprintReader';
  const archive = document.querySelector('#archive .tools');
  let reader;

  document.addEventListener('click', event => {
    if (mobile.matches || navigator.userAgentData?.mobile || event.defaultPrevented ||
        event.button !== 0 || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    const link = event.target.closest('a[href]');
    if (!link || link.hasAttribute('download') || link.target ||
        !['http:', 'https:'].includes(link.protocol)) return;

    if (link.origin !== location.origin) {
      event.preventDefault();
      window.open(link.href, '_blank', 'noopener');
      return;
    }

    // An article opened from the catalogue already occupies the reader.
    if (window.name === readerName) {
      if (link.matches('.back, header .brand, footer a') && window.opener && !window.opener.closed) {
        try {
          if (window.opener.location.href.split('#')[0] === link.href) {
            event.preventDefault();
            window.opener.focus();
          }
        } catch { /* The opener has navigated away. Follow the ordinary link. */ }
      }
      return;
    }

    if (!archive || !link.matches('#archive .title, #archive .action')) return;
    if (reader && !reader.closed) {
      // Re-selecting the current experiment should preserve its controls and scroll.
      try {
        if (reader.location.href.split('#')[0] === link.href) {
          event.preventDefault();
          reader.focus();
          return;
        }
      } catch { /* The reader may be displaying a browser-managed PDF. */ }
      reader.location.href = link.href;
    } else {
      reader = window.open(link.href, readerName);
    }
    if (reader) {
      event.preventDefault();
      reader.focus();
    }
  });
})();
