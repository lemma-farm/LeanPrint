/** Keep KaTeX's installed copyright/license text with embedded JS, CSS, and fonts. */
import fs from 'node:fs';
import path from 'node:path';

export function readKatexCss(cssPath: string): string {
  return fs.readFileSync(cssPath, 'utf8').replace(/url\((?:['"]?)(fonts\/[^)'" ]+)(?:['"]?)\)/g,
    (_all, relative: string) => {
      const bytes = fs.readFileSync(path.join(path.dirname(cssPath), relative));
      const mime = relative.endsWith('.woff2') ? 'font/woff2'
        : relative.endsWith('.woff') ? 'font/woff' : 'font/ttf';
      return `url(data:${mime};base64,${bytes.toString('base64')})`;
    });
}

export function readKatexNotice(modulePath) {
  let dir = path.dirname(path.resolve(modulePath));
  while (true) {
    const packagePath = path.join(dir, 'package.json');
    if (fs.existsSync(packagePath)) {
      const pkg = JSON.parse(fs.readFileSync(packagePath, 'utf8'));
      if (pkg.name === 'katex') {
        const licensePath = path.join(dir, 'LICENSE');
        if (!fs.existsSync(licensePath))
          throw new Error(`KaTeX license file missing: ${licensePath}`);
        return `KaTeX ${pkg.version}\n${fs.readFileSync(licensePath, 'utf8').trimEnd()}`;
      }
    }
    const parent = path.dirname(dir);
    if (parent === dir) throw new Error(`Cannot find the KaTeX package for ${modulePath}`);
    dir = parent;
  }
}

export function katexJsBanner(notice) {
  if (notice.includes('*/')) throw new Error('KaTeX license cannot be embedded in a JS comment');
  return `/*!\n${notice}\n*/`;
}

export function katexHtmlComment(notice) {
  if (notice.includes('-->')) throw new Error('KaTeX license cannot be embedded in an HTML comment');
  return `<!--\n${notice}\n-->`;
}
