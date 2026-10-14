#!/usr/bin/env python3
"""Rasterize actual generated PDFs and record geometry for human review.

PyMuPDF is an optional validation dependency, never a renderer dependency.
The report intentionally does not mark screenshots as inspected.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import sys


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pdf', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--dpi', type=int, default=90)
    args = parser.parse_args()
    try:
        import fitz
    except ImportError:
        parser.error('PDF inspection requires optional PyMuPDF; install it in the validation environment')
    args.output.mkdir(parents=True, exist_ok=True)
    pages = []
    with fitz.open(args.pdf) as document:
        for index, page in enumerate(document):
            image = args.output / f'page-{index + 1:04d}.png'
            page.get_pixmap(dpi=args.dpi, alpha=False).save(image)
            outside = []
            for block in page.get_text('blocks'):
                x0, y0, x1, y1 = block[:4]
                if x0 < -0.5 or y0 < -0.5 or x1 > page.rect.width + 0.5 or y1 > page.rect.height + 0.5:
                    outside.append({'bounds': list(block[:4]), 'text': block[4][:160]})
            pages.append({'page': index + 1, 'image': str(image.resolve()),
                          'width': page.rect.width, 'height': page.rect.height,
                          'characters': len(page.get_text()), 'outsidePage': outside,
                          'inspected': False})
        report = {'pdf': str(args.pdf.resolve()), 'pageCount': len(document),
                  'dpi': args.dpi, 'pages': pages,
                  'limitations': 'Text bounds cannot detect all clipping, overlap, missing glyphs or bad line breaks. Images require human inspection.'}
    (args.output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f'{len(pages)} pages rasterized to {args.output}')
    return int(any(page['outsidePage'] for page in pages))


if __name__ == '__main__':
    sys.exit(main())
