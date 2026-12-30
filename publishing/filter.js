const filters = document.querySelector('#filters');
const search = filters.querySelector('input');
const subject = filters.querySelector('select');
const rows = [...document.querySelectorAll('#archive li')];
const empty = document.querySelector('#empty');
const initial = new URLSearchParams(location.search).get('subject');
if (initial && [...subject.options].some(option => option.value === initial)) {
  subject.value = initial;
}

function filter() {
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
