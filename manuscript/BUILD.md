# Rebuilding the preprint

The source uses the APS REVTeX 4.2 class, Physical Review D options, one column, 11 pt and tightened lines. This is an independent manuscript. It has no author line, submission history, or author metadata. The bibliography is in [refs.bib](refs.bib). The linked paper titles use arXiv or DOI records. The two software references point to specific GitHub commits.

Use a new directory containing only `paper.tex`, `refs.bib`, `figure.py` and `check_pdf.py`. The supplied reference [disks.pdf](disks.pdf) is generated entirely from the formulas in Section II D. No external graphic is required. A recent Python 3 interpreter suffices for the figure. The PDF audit uses pypdf and pdfplumber. The tested versions were 6.21.4 and 0.11.9 respectively.

~~~bash
python -B figure.py
tectonic --untrusted --keep-logs paper.tex
python -B check_pdf.py
pdftoppm -png -scale-to 950 paper.pdf page
~~~

For an existing Tectonic bundle add `--only-cached`. The tested build used Tectonic 0.17.0, REVTeX 4.2e, the APS bibliography style supplied by that distribution and no local style patches. The Windows build printed a Fontconfig configuration diagnostic and the APS BibTeX style reported its `jnrlst` setting. There were no missing items, unresolved destinations, undefined references or box overflow diagnostics. The automatic check verifies all 21 bibliography links from the text, 22 distinct external URLs including the versioned repository, internal target pages, title, absence of author metadata, font embedding and margins. It does not assess whether a source supports a scientific claim.

Inspect the rendered pages after rebuilding. The reference copy has 12 pages, 39 numbered equations and one two-panel figure. Pages 1–2 contain the statements and figure, 3–5 derive the capture test and visible boundary, 5–8 prove the disk results, and 8–11 analyze the widths and report the checks. The linked bibliography ends on page 12. Creation timestamps and font subsetting can change file hashes. Compare the text, equations and rendered pages across builds.
