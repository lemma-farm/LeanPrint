"""Shared independently authored plan fixtures for physical native layout tests."""
from copy import deepcopy
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MIGRATION = ROOT / "tests/corpus/python_migration.json"
SEED = ROOT / "output/acceptance/heldout-plan.json"


def formula(tex: str) -> dict:
    return {"tex": tex, "source": None, "references": [], "provenance":
            {"legacy": {"description": "independent layout stress operand"}},
            "leanFallback": None, "fragments": [], "evidence": None,
            "equation": None, "display": False}


def leaf(tex: str) -> dict:
    return {"kind": "formula", "expr": formula(tex)}


def group(*values: dict, label: str = "All hold", role: str = "sequence") -> dict:
    return {"kind": "group", "role": role, "label": label, "children": list(values)}


def rekey(value, path: str):
    """Reproduce Core.Plan's structural node keys after a synthetic layout edit."""
    if isinstance(value, list):
        return [rekey(child, f"{path}/{i}") for i, child in enumerate(value)]
    if not isinstance(value, dict):
        return value
    protected = {"evidence", "logicalEvidence", "originalBinding", "provenance", "source"}
    result = {key: child if key in protected else rekey(child, path + "/" + key)
              for key, child in value.items()}
    if "kind" in value or "tex" in value:
        result["nodeKey"] = path
    return result


def canonical_rekey(value: dict, path: str, contract_version: int) -> dict:
    result = rekey(value, path)
    if contract_version >= 2:
        def strip_fragment_keys(node, inside_fragments: bool = False):
            if isinstance(node, list):
                for item in node:
                    strip_fragment_keys(item, inside_fragments)
            elif isinstance(node, dict):
                if inside_fragments:
                    node.pop("nodeKey", None)
                for key, item in node.items():
                    strip_fragment_keys(item, inside_fragments or key == "fragments")
        strip_fragment_keys(result)
    return result


def declaration_blocks(blocks: list[dict]):
    for block in blocks:
        if block["kind"] == "declaration":
            yield block["value"]
        else:
            yield from declaration_blocks(block.get("children", []))


def seed_declarations(seed: dict) -> list[dict]:
    """Derive v2's index from its ordered blocks; check v1 duplication."""
    declarations = list(declaration_blocks(seed["blocks"]))
    if seed["contractVersion"] == 1:
        if seed.get("declarations") != declarations:
            raise AssertionError("Held-out v1 index differs from its blocks")
    elif seed["contractVersion"] in (2, 3):
        if "declarations" in seed:
            raise AssertionError("Held-out plan contains duplicate declarations")
    else:
        raise AssertionError("Held-out seed has an unknown plan contract")
    return declarations


def replace_single_declaration(plan: dict, declaration: dict) -> None:
    plan["blocks"] = [{"kind": "declaration", "value": declaration}]
    if plan["contractVersion"] == 1:
        plan["declarations"] = [declaration]
    else:
        plan.pop("declarations", None)


def single_declaration(seed: dict, kind: str = "theorem") -> dict:
    candidates = [d for d in seed_declarations(seed) if d["kind"] == kind and
                  (kind != "theorem" or d["id"] == "HeldOut.sum_comm")]
    if not candidates:
        raise AssertionError(f"Held-out seed lacks {kind} declaration")
    d = deepcopy(candidates[0])
    if kind == "theorem":
        d["displayBody"] = leaf("a = a")
        d["body"] = leaf("a = a")
        d["signature"] = None
        d["logicalEvidence"]["signature"] = None
        if seed["contractVersion"] >= 3:
            d["introduction"] = {"signature": None, "lead": None, "label": ""}
    d = canonical_rekey(d, d["occurrenceKey"], seed["contractVersion"])
    entry = {"selectionKey": d["selectionKey"], "declarationId": d["id"],
             "occurrenceKey": d["occurrenceKey"]}
    plan = deepcopy(seed)
    plan["title"] = "Frozen layout regression ports"
    replace_single_declaration(plan, d)
    plan["diagnostics"] = {"version": 1, "entries": []}
    plan["coverage"] = {"version": 1, "selectionKnown": True,
                        "selected": [{"key": d["selectionKey"],
                                      "declarationId": d["id"], "disposition": "render",
                                      "reason": None}],
                        "rendered": [entry], "fallback": [], "unavailable": [],
                        "omitted": [], "accountingComplete": True,
                        "counts": {"selected": 1, "rendered": 1, "fallback": 0,
                                   "unavailable": 0, "omitted": 0}}
    return plan


def _binding(seed: dict, number: int, tex: str, ident: str) -> dict:
    source_decl = next(d for d in seed_declarations(seed)
                       if d["id"] == "HeldOut.sum_comm" and d["kind"] == "theorem")
    source = source_decl["displayBody"]["bindings"][number]
    b = deepcopy(source)
    b["id"] = ident
    b["originalBinding"]["id"] = ident
    b["tex"] = tex
    b["formula"] = formula(tex)
    b["originalBinding"]["display"] = formula(tex)
    for key in ("type",):
        b["originalBinding"][key]["fragments"] = []
        b["originalBinding"][key]["references"] = []
    return b


def scope(label: str, bindings: list[dict], body: dict, *, continuation: str = "",
          join: bool = False, compact: bool = False) -> dict:
    return {"kind": "scope", "label": label, "assumptions": label == "Assume that",
            "bindings": bindings, "continuation": continuation, "body": body,
            "compactBody": compact, "joinNextScope": join}



def source_document() -> dict:
    proposition = {"tex": "P", "logical": {"kind": "formula", "expr": {"tex": "P"}}}
    return {
        "schema": 2, "mode": "pretty", "title": "Specification fixture",
        "preamble": "", "glyphs": {}, "declarations": [{
            "name": "Specification.Parcel", "title": "Parcel", "kind": "structure",
            "section": "", "doc": "", "leanType": "Type", "hasSorry": False,
            "newPage": False, "htmlMacros": {}, "type": {"tex": "Type"},
            "parameters": [], "parents": [], "lhs": {"tex": "Parcel"},
            "fields": [{"name": "positive", "doc": "Explicit field explanation.",
                        "isProp": True, "type": proposition, "bindingTex": "P",
                        "parent": False}],
        }],
    }
