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

// Keep the list on the page even on touch screens and browsers without
// Popover support. A system dropdown consumes the first click outside it.
subject.id = 'subject-list';
subject.size = Math.max(2, subject.options.length + subject.querySelectorAll('optgroup').length);
subject.hidden = true;
subjectButton.type = 'button';
subjectButton.setAttribute('aria-haspopup', 'listbox');
subjectButton.setAttribute('aria-controls', subject.id);
subjectButton.setAttribute('aria-expanded', 'false');
subject.before(subjectButton);

function placeList() {
  if (subject.hidden) return;
  const rect = subjectButton.getBoundingClientRect();
  // On narrow screens Search sits above the button. Keep both controls clear.
  const top = filters.getBoundingClientRect().top;
  const below = innerHeight - rect.bottom;
  const above = top - document.querySelector('header').getBoundingClientRect().bottom;
  const up = above > below;
  Object.assign(subject.style, {
    left: rect.left + 'px', width: rect.width + 'px',
    top: up ? 'auto' : rect.bottom + 4 + 'px',
    bottom: up ? innerHeight - top + 4 + 'px' : 'auto',
    maxHeight: Math.max(80, (up ? above : below) - 12) + 'px'
  });
}

function closeList(restoreFocus = false) {
  subject.hidden = true;
  subjectButton.setAttribute('aria-expanded', 'false');
  if (restoreFocus) subjectButton.focus({preventScroll: true});
}

subjectButton.addEventListener('click', () => {
  if (!subject.hidden) return closeList();
  subject.hidden = false;
  subjectButton.setAttribute('aria-expanded', 'true');
  placeList();
  subject.focus({preventScroll: true});
});

// Dismiss before the browser places the caret. Leave the original click and
// its focus destination intact, including clicks on the Search label or icon.
function dismissOutside(event) {
  if (!subject.hidden && !subject.contains(event.target) && !subjectButton.contains(event.target)) {
    closeList();
  }
}
document.addEventListener('pointerdown', dismissOutside, true);
document.addEventListener('focusin', dismissOutside);

// A tap may change the selection without firing a click on the option.
// Keep the list open while navigating with arrow keys or typeahead.
let touchSelection = false;
subject.addEventListener('pointerdown', event => {
  touchSelection = event.pointerType === 'touch';
});
subject.addEventListener('click', event => {
  if (event.target.matches('option')) closeList(true);
});
subject.addEventListener('keydown', event => {
  touchSelection = false;
  if (event.key === 'Tab' && event.shiftKey) {
    event.preventDefault();
    search.focus();
  } else if (['Escape', 'Enter', ' '].includes(event.key)) {
    event.preventDefault();
    closeList(true);
  }
});
window.addEventListener('resize', placeList);
window.addEventListener('scroll', placeList);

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
subject.addEventListener('change', () => {
  updateSubject();
  if (touchSelection) closeList(true);
});
empty.querySelector('button').onclick = () => {
  subject.value = search.value = '';
  updateSubject();
  search.focus();
};
window.addEventListener('pageshow', filter);
filter();
