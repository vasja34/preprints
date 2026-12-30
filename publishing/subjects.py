"""Subject labels from the Hexagon form and identifiers from https://msc2020.org/MSC_2020.csv."""
from dataclasses import dataclass
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
GROUPS = json.loads((HERE / 'subjects.json').read_text())
NAMES = {code: name for group in GROUPS.values() for code, name in group.items()}
MSC = frozenset((HERE / 'msc2020.txt').read_text().split())
HEADING = '## Subject classification'


def label(code):
    return f'{code} — {NAMES[code]}'


@dataclass(frozen=True)
class Subjects:
    primary: str
    secondary: tuple[str, ...]
    codes: tuple[str, ...]

    def __post_init__(self):
        fields = (self.primary, *self.secondary)
        for kind, values, allowed in [('subject', fields, NAMES), ('MSC2020', self.codes, MSC)]:
            if len(values) < 2 or len(set(values)) != len(values):
                raise ValueError(f'Expected a primary and distinct secondary {kind} codes')
            for code in values:
                if code not in allowed:
                    raise ValueError(f'Unknown {kind} code {code!r}')
        # Hexagon offers both names of several arXiv cross-list aliases.
        if len({NAMES[c] for c in fields}) != len(fields):
            raise ValueError('Do not use a subject and its alias together')

    def msc(self):
        return f'Primary {self.codes[0]}. Secondary {", ".join(self.codes[1:])}.'

    def markdown(self):
        def item(code):
            return f'`{code}` — {NAMES[code]}'
        secondary = ' · '.join(map(item, self.secondary))
        codes = ', '.join(f'`{c}`' for c in self.codes[1:])
        return (f'{HEADING}\n\n'
                f'- **Primary Subject** {item(self.primary)}\n'
                f'- **Secondary Subjects** {secondary}\n'
                f'- **[MSC2020](https://msc2020.org/)** Primary `{self.codes[0]}` · Secondary {codes}')

    @classmethod
    def read(cls, path):
        text = path.read_text(encoding='utf-8')
        if text.splitlines().count(HEADING) != 1:
            raise ValueError(f'{path}: expected one {HEADING} section')
        section = text.split(HEADING + '\n', 1)[1].split('\n## ', 1)[0].strip()
        try:
            first, other, msc = section.splitlines()
            primary, = re.findall(r'`([^`]+)`', first)
            result = cls(primary, tuple(re.findall(r'`([^`]+)`', other)),
                         tuple(re.findall(r'`([^`]+)`', msc)))
        except ValueError as exc:
            raise ValueError(f'{path}: invalid classification ({exc})') from exc
        if HEADING + '\n\n' + section != result.markdown():
            raise ValueError(f'{path}: check subject names and Primary / Secondary labels')
        return result
