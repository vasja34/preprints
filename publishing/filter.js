const filters = document.querySelector('#filters');
const search = filters.querySelector('input');
const area = filters.querySelector('select');
const rows = [...document.querySelectorAll('li')];
const empty = document.querySelector('#empty');
function filter() {
  const words = search.value.trim().toLowerCase().split(/\s+/);
  let count = 0;
  for (const row of rows) {
    const text = (row.textContent + ' ' + row.dataset.keywords).toLowerCase();
    row.hidden = (area.value && row.dataset.area !== area.value) || !words.every(w => text.includes(w));
    if (!row.hidden) count++;
  }
  document.querySelector('#count').textContent = count;
  empty.hidden = count !== 0;
}
filters.hidden = false;
filters.addEventListener('input', filter);
empty.querySelector('button').onclick = () => {
  area.value = search.value = '';
  filter();
  search.focus();
};
window.addEventListener('pageshow', filter);
