const filters = document.querySelector('#filters');
const search = filters.querySelector('input');
const subject = filters.querySelector('select');
const subjectButton = document.createElement('button');
const rows = [...document.querySelectorAll('#archive li')];
const empty = document.querySelector('#empty');
const initial = new URLSearchParams(location.search).get('subject');
if (initial && [...subject.options].some(option => option.value === initial)) {
  subject.value = initial;
}

function filter() {
  subjectButton.textContent = subject.selectedOptions[0].textContent;
  const words = search.value.trim().toLowerCase().split(/\s+/);
  let count = 0;
  for (const row of rows) {
    const text = (row.textContent + ' ' + row.dataset.keywords).toLowerCase();
    row.hidden = (subject.value !== '' && row.dataset.subject !== subject.value) ||
      !words.every(word => text.includes(word));
    if (!row.hidden) count++;
  }
  document.querySelector('#count').textContent = count;
  empty.hidden = count !== 0;
}

// A system dropdown can swallow the click that should focus Search. Use a
// single-select list inside the page so light dismissal leaves that click intact.
if ('showPopover' in subject && !matchMedia('(pointer: coarse)').matches) {
  subject.popover = 'auto';
  subject.size = subject.options.length + subject.querySelectorAll('optgroup').length;
  subject.autofocus = true;
  subjectButton.type = 'button';
  subjectButton.setAttribute('aria-haspopup', 'listbox');
  subjectButton.popoverTargetElement = subject;
  subject.before(subjectButton);

  function placeList() {
    const rect = subjectButton.getBoundingClientRect();
    const below = innerHeight - rect.bottom;
    const above = rect.top - document.querySelector('header').getBoundingClientRect().bottom;
    const up = above > below;
    Object.assign(subject.style, {
      left: rect.left + 'px', width: rect.width + 'px',
      top: up ? 'auto' : rect.bottom + 4 + 'px',
      bottom: up ? innerHeight - rect.top + 4 + 'px' : 'auto',
      maxHeight: Math.max(80, (up ? above : below) - 12) + 'px'
    });
  }
  subject.addEventListener('beforetoggle', event => {
    if (event.newState === 'open') placeList();
  });
  subject.addEventListener('click', event => {
    if (event.target.matches('option')) subject.hidePopover();
  });
  subject.addEventListener('keydown', event => {
    if (event.key === 'Enter' || event.key === ' ') {
      event.preventDefault();
      subject.hidePopover();
    }
  });
  subject.addEventListener('blur', event => {
    if (event.relatedTarget !== subjectButton) subject.hidePopover();
  });
  window.addEventListener('resize', () => { if (subject.matches(':popover-open')) placeList(); });
  window.addEventListener('scroll', () => { if (subject.matches(':popover-open')) placeList(); });
}

function updateSubject() {
  filter();
  if (location.protocol === 'file:') return;
  const url = new URL(location.href);
  if (subject.value) url.searchParams.set('subject', subject.value);
  else url.searchParams.delete('subject');
  history.replaceState(history.state, '', url);
}

filters.hidden = false;
search.addEventListener('input', filter);
subject.addEventListener('change', updateSubject);
empty.querySelector('button').onclick = () => {
  subject.value = search.value = '';
  updateSubject();
  search.focus();
};
window.addEventListener('pageshow', filter);
filter();
