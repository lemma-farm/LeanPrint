/** Locate the widest rendered nodes in an existing standalone HTML target.
 * PLAYWRIGHT_MODULE=... node experiments/runtime/overflow_probe.mjs FILE.html [WIDTH]
 */
import path from 'node:path';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const file = path.resolve(process.argv[2]);
const width = Number(process.argv[3] ?? 360);
const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width, height: 900}});
  await page.goto(pathToFileURL(file).href, {waitUntil: 'load'});
  const result = await page.evaluate(() => ({documentScrollWidth: document.documentElement.scrollWidth,
    bodyScrollWidth: document.body.scrollWidth, overflowing: [...document.body.querySelectorAll('*')]
    .map(node => ({node, rect: node.getBoundingClientRect()}))
    .filter(({node, rect}) => rect.right > innerWidth + 1 || rect.left < -1
      || node.scrollWidth > node.clientWidth + 1)
    .sort((a, b) => b.node.scrollWidth - a.node.scrollWidth).slice(0, 35)
    .map(({node, rect}) => ({tag: node.tagName, class: node.className?.baseVal
      ?? node.className, left: Math.round(rect.left), right: Math.round(rect.right),
    scrollWidth: node.scrollWidth, clientWidth: node.clientWidth,
    text: node.textContent?.slice(0, 130)}))}));
  console.log(JSON.stringify(result, null, 2));
} finally { await browser.close(); }
