# Optional Verso adapter

This supported package integrates LeanPrint through Verso's public APIs.
The LeanPrint core has no dependency on Verso or any particular document genre.

| Import | Use |
| --- | --- |
| `LeanPrintVerso.Generic` | Native nodes and structural projections for a host genre |
| `LeanPrintVerso.Manual` | Public Manual extensions with HTML/TeX callbacks |
| `LeanPrintVerso.Blog` | Blog adapter |
| `LeanPrintVerso.Interactive` | Opt-in Manual panels using a host-supplied browser asset |
| `LeanPrintVerso.TeXBody` | Embeddable `Verso.Output.TeX` content, default component style and traversal trace |
| `LeanPrintVerso.Examples.Article` | Complete article example around that TeX body |
| `LeanPrintVerso.RenderTeX` | Compatibility entry for the earlier complete article API |

The default `LeanPrintVerso` umbrella includes genre adapters. It does not import
the article example or launch a PDF process. The `leanprint-tex` executable is a
maintained example consumer with file IO, strict layout checks, and two-pass
LuaLaTeX invocation. Its template is not required by editor/website hosts.

Build with `lake build` in this directory; build the command with
`lake build leanprint-tex`. See [installation](../../docs/INSTALL.md),
[the PDF example](../../examples/pdf/README.md), and
[host integration](../../docs/HOST_INTEGRATION.md). No upstream Verso source
patches, copied dispatchers, or module shadowing are required.
