"""Validate a compiled copy without editing it. Run in the build directory."""
import hashlib
import re
from pathlib import Path
from collections import Counter
from pypdf import PdfReader
import pdfplumber


def require(ok, what):
    if not ok:
        raise RuntimeError(what)


tex = Path('paper.tex').read_text('utf-8-sig')
bib = Path('refs.bib').read_text('utf-8-sig')
require(tex.startswith(r'\documentclass[aps,prd,onecolumn,11pt,tightenlines,amsmath,amssymb,nofootinbib]{revtex4-2}'), 'class')
require(not re.search(r'\\author\b|Anonymous|TODO|\\affiliation\b', tex), 'byline or placeholder')
require('pdfauthor={}' in tex, 'author setting')
keys = set(re.findall(r'@misc\{(\w+),', bib))
calls = {k for group in re.findall(r'\\cite\{([^}]+)\}', tex) for k in group.split(',')}
require(keys == calls, 'citations ' + str(keys ^ calls))
urls = set(re.findall(r'\\href\{([^}]+)\}', bib))
require(len(urls) == len(keys) and all(u.startswith('https://') for u in urls), 'unique reference links')
require(set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}', tex)) <= set(re.findall(r'\\label\{([^}]+)\}', tex)), 'cross references')
if Path('paper.log').is_file():
    log = Path('paper.log').read_text('utf-8', errors='replace')
    print(next(line for line in log.splitlines() if line.startswith('Document Class:')))
    require(not re.search(r'Overfull|Underfull|undefined|multiply defined|LaTeX Warning|rerun to get', log, re.I), 'check log')
if Path('paper.blg').is_file():
    warnings = [line for line in Path('paper.blg').read_text().splitlines() if line.startswith('Warning')]
    print('Bibliography diagnostics', warnings)
    require(all(x.startswith('Warning--jnrlst') for x in warnings), 'BibTeX warnings')

pdf = PdfReader('paper.pdf')
require(not pdf.metadata.get('/Author') and not pdf.is_encrypted, 'author or encryption')
require(pdf.metadata.title == re.search(r'\\title\{([^}]+)\}', tex)[1], 'title')
print(pdf.metadata.title)
print('PDF author', repr(pdf.metadata.get('/Author')))
targets = pdf.named_destinations
internal, external = Counter(), Counter()
fonts = set()
for i, page in enumerate(pdf.pages, 1):
    for ref in page['/Annots'] if '/Annots' in page else ():
        ann = ref.get_object()
        require(ann['/Subtype'] == '/Link', 'non-link annotation')
        a = ann['/A']
        if a['/S'] == '/URI':
            external[a['/URI']] += 1
        else:
            require(a['/S'] == '/GoTo' and a['/D'] in targets, 'unresolved PDF action')
            dest = targets[a['/D']]
            require(0 <= pdf.get_destination_page_number(dest) < len(pdf.pages), 'PDF target')
            internal[a['/D']] += 1
    for ref in page['/Resources']['/Font'].values():
        f = ref.get_object()
        if '/DescendantFonts' in f:
            f = f['/DescendantFonts'][0].get_object()
        require(any(x in f['/FontDescriptor'] for x in ('/FontFile','/FontFile2','/FontFile3')), 'font embedding')
        fonts.add(f['/BaseFont'].split('+')[-1])
release = 'https://github.com/Myles-Li/kerr-shadow-geometry/tree/v1.0.0'
require(release in tex and external[release] > 0, 'release link')
require(set(external) == urls | {release}, 'external links ' + str(set(external)^(urls | {release})))
require({'cite.'+k for k in keys} <= set(internal), 'missing bibliography links')
require(any(k.startswith('equation.') for k in internal), 'equation links')
print('Internal links', sum(internal.values()), 'unique targets', len(internal))
print('External links', sum(external.values()), 'unique URLs', len(external))
print('Cited items', len(keys), 'embedded fonts', sorted(fonts))
with pdfplumber.open('paper.pdf') as p:
    for i, page in enumerate(p.pages,1):
        t = page.extract_text()
        require(t and len(t) > 70 and not re.search(r'\?\?|Anonymous|TODO', t), 'content page '+str(i))
        edges = [min(c['x0'] for c in page.chars), min(c['top'] for c in page.chars),
                 page.width-max(c['x1'] for c in page.chars), page.height-max(c['bottom'] for c in page.chars)]
        print(f'Page {i:2}   text characters {len(t):4}   margins in pt', *(round(x,1) for x in edges))
        require(min(edges)>20, 'margin page '+str(i))
for f in ('paper.tex','refs.bib','disks.pdf','paper.pdf'):
    print(hashlib.sha256(Path(f).read_bytes()).hexdigest(),f)
print('PDF checks passed.')
