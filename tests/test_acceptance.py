"""Independent corpus expectations and checks for generated target artifacts.

The eight expected files were captured from source projects before the new
renderers. Never rewrite them from a LeanPrint output. `scripts/validate.py`
calls `check_generated` in full mode; missing products are reported as blocked.
"""
from __future__ import annotations

import hashlib
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "tests/corpus"
MANIFEST = CORPUS / "manifest.json"
EXPECTED = CORPUS / "expected"
TARGETS = (
    "ckn-expressions", "ckn-reference", "ckn-targets", "heat-targets",
    "kdv-targets", "coarse-de-giorgi", "coarse-de-giorgi-mathlib", "navier-stokes",
)
SHA256 = re.compile(r"^[0-9a-f]{64}$")

# Human-reviewed, source-anchored changes to the full pinned CKN definition
# bodies. Each pair is a whole-string digest: no global TeX normalization can
# hide another change in the same body. The other changed bodies remain red.
REVIEWED_CKN_BODIES = {
    "CKNChallenge.testFunctions": {
        "old": "9464ba45d98937c4426b07d33115a4cd0cc5dbf123185bfcfb5adf4c9edf571b",
        "new": "884f5a782e4d22270e92119bb34cd0af2569dae9e34bdb5f0b2b3fbe0e9add3f",
        "source": ("ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω",),
        "review": "https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CKN_DELTA_LEDGER.md; lines 62–67",
    },
    "CKNChallenge.parabolicHausdorffMeasure": {
        "old": "dec0c47cbda2c6043a00da68bd1c2286e728816e44fa4b91b5a5da1da7b1410e",
        "new": "6b05c2ab476f0302ee7e596453fb7ef88b6daf89cf79ecc5e9366275d4e83909",
        "source": ("(Metric.Snowflaking.homeomorph : Rpar ≃ₜ ℝ)",
                   "(Measure.hausdorffMeasure d : Measure (ℝ³ × Rpar))"),
        "review": "https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CKN_DELTA_LEDGER.md; lines 235–239",
    },
    "CKNChallenge.aeHolderNormOn": {
        "old": "5526549d23d4758b2dfebb0941b9da2d087af56710212fb52d961e83b8d52696",
        "new": "abe41b7a1fcdd882f466d58b784a90a2f6831a642f3dd13b45a42851eca43c80",
        "source": ("w =ᵐ[volume.restrict U] g",
                   "(⨆ x : U, ‖w x‖ₑ) + eHolderNorm γ (U.domRestrict w)"),
        "review": "https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CKN_DELTA_LEDGER.md; lines 250–255",
    },
    "CKNChallenge.SatisfiesLocalEnergyInequality": {
        "old": "44dd91c02aa5bc78e2d23e206b4f674baffe52e489211d33a42f47e66d691c62",
        "new": "50a81d70bc5b363990f84f7e9d17abbacb3df5aba86a56d98027b0a57a307f2c",
        "source": ("2 * ∫ z in Ω ×ˢ I, ⟪data.Dxu z, data.Dxu z⟫ₕₛ * ψ z",
                   "‖data.u z‖ ^ 2"),
        "review": "https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CKN_DELTA_LEDGER.md; lines 195–202",
    },
    "CKNChallenge.singularSet": {
        "old": "eb4f5df7bda7813512c2d9a936026e4c920c41a0ca7058fb7543789fbab8f2b8",
        "new": "50981923899d9fd636336feb6dd9d26fe1189be6576e9a088bdf2d93a04af07c",
        "source": ("{z ∈ Ω ×ˢ I | ¬IsHolderRegularPoint u z}",),
        "review": "https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CKN_DELTA_LEDGER.md; lines 269–271",
    },
    "CKNChallenge.betaSq": {
        "old": "5ee3816f366eed81ebfa8867d2a3896146b3c3138cac55deef6180dfe46e36f4",
        "new": "5f36c9f95238a19e878c5bad93025cacc0d2e5df167f8c1ce07d2acbfd01b891",
        "source": ("(ENNReal.ofReal r)⁻¹ *",
                   "∫⁻ z in Q r z₀, ENNReal.ofReal ⟪Dₓu z, Dₓu z⟫ₕₛ"),
        "review": "https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CKN_DELTA_LEDGER.md; lines 293–297",
    },
}

# The source uses `g 0`, so the old g_x display was wrong. These are exact
# whole-field replacements, not a variable-name normalization rule.
REVIEWED_NAVIER_FIELDS = {
    ("NavierStokes.PrimaryRepresentatives.ReferenceCone", "theta_neg", "typeTex"):
        (r"g_{x} < 0", r"g_{0} < 0"),
    ("NavierStokes.PrimaryRepresentatives.ReferenceCone", "opening_pos", "typeTex"):
        (r"0 < 2 \cdot F \cdot g_{x} + \lVert g\rVert^{2}",
         r"0 < 2 \cdot F \cdot g_{0} + \lVert g\rVert^{2}"),
}
REVIEWED_NAVIER_FALLBACKS = {
    ("NavierStokes.FiniteResidual.Decomposition", "pressure_reconstruction"):
        ("95c269fdcc656661a78fc8c4aa83307c906fd4251ff7ba628964ec0c9b2dd795",
         "17ffb4ed21e426b6a8b8507aa0ba3eed2397d6f84dadb1d9fdc8626c49ca4a65",
         ("pressure_reconstruction", "ActualPrimary.commonGauge")),
    ("NavierStokes.ActualCycleCoherence.Coherent", "labels"):
        ("c348558907ff76da3bda37f5e3ba735e968a4f775fb26716fc787a701c3a4085",
         "d8a64cc5d6790b23720f718363a6ed79c56b383109b4a637f8d36d480065deeb",
         ("labels :", "activeLabels standardRegion")),
    ("NavierStokes.NaturalProfile.ProfileFamily", "mixed_error"):
        ("23457868f02031efd8866d55595af1b20a15ff45977be957906db528739b56b1",
         "2e47e236da4e00e9a6de333ab81c537727bde60638f0661d4ea5c0ef0d10fdba",
         ("mixed_error :", "d.coefficients.epsilon_pos")),
}

KDV_SOURCE_SHA256 = "dcc4320a74021b48c3b5ac358f57979353dda3ea0ca8c7ef53a66c7f72759619"
KDV_GROUPED_FIELDS = frozenset(("jointlyMeasurable", "functionMemLp",
                                "derivativeMemLp", "timeContinuous"))

COARSE_SOURCE_SHA256 = {
    "coarse-de-giorgi": "8f4508119df6dd58de70ae9ffc143ff30ea04987b1d7fe5e79713fc698111517",
    "coarse-de-giorgi-mathlib": "2384fb14100a3faebf87032d511d9bbf0559abaa08235d1564f44e19c48b7a21",
}
COARSE_COERCION_THEOREMS = {
    "localBoundednessLpLq": 2, "harnackLpLq": 1,
    "weakHarnackLpLq": 1, "localBoundednessUniform": 1,
}
COARSE_POLYNOMIAL_INTERVAL_FIELDS = frozenset((
    "uniformEllipticity", "positivePartSubsolution", "traceBound", "momentBounds",
    "positivePartHeight", "positivePartLpBounds",
))


def _coarse_source(target: str) -> str | None:
    if target not in COARSE_SOURCE_SHA256:
        return None
    source_name = ("CoarseDeGiorgiMathlib.lean" if target.endswith("mathlib")
                   else "CoarseDeGiorgi.lean")
    source = CORPUS / "projects/analysisdefs/AnalysisDefsTargets" / source_name
    return source.read_text(encoding="utf-8") if \
        file_digest(source) == COARSE_SOURCE_SHA256[target] else None


def _reviewed_coarse_root(target: str, declaration: str,
                          old: Any, new: Any) -> bool:
    if not isinstance(old, str) or not isinstance(new, str):
        return False
    count = COARSE_COERCION_THEOREMS.get(declaration.split(".")[-1])
    authored = _coarse_source(target)
    if not (count and authored and "((↑d) - 1)" in authored and
            old.count("d - 1") == count):
        return False
    expected = old.replace("d - 1", r"{d}_{(\mathbb R)} - 1")
    return expected == new or _paired_parenthesis_layout_only(expected, new)


def _reviewed_coarse_normed_phrase(target: str, declaration: str,
                                   old: Any, new: Any) -> bool:
    """Approve only typed real-vector-space wording at three known roots."""
    if not isinstance(old, str) or not isinstance(new, str):
        return False
    simple = "AnalysisDefs.Analysis.scalarTestNegativeSobolevSize"
    mathlib_base = "AnalysisDefsTargets.CoarseDeGiorgiMathlib."
    if target == "coarse-de-giorgi" and declaration == simple:
        source = CORPUS / "projects/analysisdefs/AnalysisDefsTargets/upstream.lean"
        target_source = _coarse_source(target)
        if (file_digest(source) !=
                "668c210192bf731f98b06fbe19fef27f7e96cc613e45c79d0b184ea0f4c2f6e1" or
                target_source is None or
                '#render AnalysisDefs.Analysis.scalarTestNegativeSobolevSize' not in
                target_source):
            return False
        authored, names = source.read_text(encoding="utf-8"), ("F",)
    elif target == "coarse-de-giorgi-mathlib" and declaration in (
            mathlib_base + "scalarTestNegativeSobolevSize",
            mathlib_base + "TestFunctions"):
        authored = _coarse_source(target)
        names = ("E", "F") if declaration.endswith(".TestFunctions") else ("F",)
    else:
        return False
    if authored is None:
        return False
    if declaration.endswith(".TestFunctions"):
        source_signature = ("def TestFunctions\n"
                            "    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]\n"
                            "    (Ω : Set E) (F : Type*) [NormedAddCommGroup F] "
                            "[NormedSpace ℝ F]")
    else:
        source_signature = ("def scalarTestNegativeSobolevSize {d : ℕ} {F : Type*} "
                            "[NormedAddCommGroup F]\n"
                            "    [NormedSpace ℝ F] [CompleteSpace F]")
    if source_signature not in authored:
        return False
    expected = old
    for name in names:
        before = name + r"\text{ is a normed }\mathbb R\text{-vector space}"
        after = "(" + name + r"\text{ is a normed vector space over }\mathbb R)"
        if expected.count(before) != 1:
            return False
        expected = expected.replace(before, after)
    return expected == new or _physical_break_only(expected, new)


def _reviewed_kdv_binding(declaration: str, field: str, property_name: str,
                          old: Any, new: Any) -> bool:
    """Keep the four authored unpack-field bindings exact apart from TeX grouping."""
    if (declaration != "AnalysisDefsTargets.KdV.HasH1Regularity" or
            field not in KDV_GROUPED_FIELDS or property_name != "bindingTex" or
            not isinstance(old, str) or not isinstance(new, str)):
        return False
    source = CORPUS / "projects/analysisdefs/AnalysisDefsTargets/KdV.lean"
    if file_digest(source) != KDV_SOURCE_SHA256 or \
            "unpack data as ⟨u, Dₓu, _⟩" not in source.read_text(encoding="utf-8"):
        return False
    expected_derivative_occurrences = 2 if field == "derivativeMemLp" else 1
    if (old.count("D_{x}u'") != expected_derivative_occurrences or
            old.count("D_xu_{(u,D_{x}u)}") != 1):
        return False
    expected = old.replace("D_{x}u'", "§derivative§").replace(
        "D_xu_{", "{D_xu}_{").replace("u'", "{u'}").replace(
        "§derivative§", "{D_{x}u'}")
    return expected == new and new != old


def _reviewed_kdv_parent_alias(declaration: str, field: str, property_name: str,
                               old: Any, new: Any, plan_verified: bool) -> bool:
    """Require the pinned source's projection alias in exactly three field strings."""
    if (not plan_verified or declaration != "AnalysisDefsTargets.KdV.H1Solution" or
            (field, property_name) not in (("toKdVData", "bindingTex"),
                                           ("regularity", "bindingTex"),
                                           ("regularity", "typeTex")) or
            not isinstance(old, str) or not isinstance(new, str)):
        return False
    source = CORPUS / "projects/analysisdefs/AnalysisDefsTargets/KdV.lean"
    if (file_digest(source) != KDV_SOURCE_SHA256 or
            'attribute [tex_name r"\\mathit{data}"] H1Solution.toKdVData' not in
            source.read_text(encoding="utf-8") or
            old.count("(u,D_xu)") != 1):
        return False
    return old.replace("(u,D_xu)", r"\mathit{data}") == new


def _reviewed_kdv_ae_theorem(declaration: str, old: Any, new: Any) -> bool:
    """Move only the source's almost-everywhere binder before its equality."""
    if (declaration != "AnalysisDefsTargets.KdV.nonDispersiveSchwartzSolutionsAreMultiSolitons" or
            not isinstance(old, str) or not isinstance(new, str)):
        return False
    source = CORPUS / "projects/analysisdefs/AnalysisDefsTargets/KdV.lean"
    if file_digest(source) != KDV_SOURCE_SHA256 or \
            "(_initialTrace : ∀ᵐ x ∂volume, sol.u ⟨x, 0⟩ = u₀ x)" not in \
            source.read_text(encoding="utf-8"):
        return False
    old_part = (r"u_{\operatorname{Sol}}(x,0) = u_0(x)\quad\text{for a.e. }"
                r"x\in \mathbb R^{1}")
    new_part = (r"\text{For almost every }x \in \mathbb R^{1},\;\bigl["
                r"u_{\operatorname{Sol}}(x,0) = u_0(x)\bigr]")
    return old.count(old_part) == 1 and old.replace(old_part, new_part) == new


def _reviewed_coarse_field(target: str, declaration: str, field: str,
                           property_name: str, old: Any, new: Any) -> bool:
    """Accept only exact source-backed notation and layout in named fields."""
    if (target not in COARSE_SOURCE_SHA256 or
            property_name not in ("bindingTex", "typeTex") or
            not isinstance(old, str) or not isinstance(new, str)):
        return False
    authored = _coarse_source(target)
    if authored is None:
        return False
    if declaration.endswith(".IsWeightedSobolevApproximation") and field in (
            "meanEnergyCauchy", "locallyL1Convergent"):
        pair_count = (2 if target == "coarse-de-giorgi-mathlib" and
                      field == "meanEnergyCauchy" else
                      1 if field == "locallyL1Convergent" else 0)
        if (pair_count and f"{field} : ∀" in authored and
                old.count(r"\left(") == pair_count and
                old.count(r"\right)") == pair_count):
            expected = old.replace(r"\left(", r"\Bigl(").replace(
                r"\right)", r"\Bigr)")
            return new == expected or _physical_break_only(expected, new)
    if declaration.endswith(".IsAdmissibleCoefficient") and field in (
            "traceIntegrable", "inverseTraceIntegrable") or \
            declaration.endswith(".IsWeightedSmoothCore") and field == "integrable":
        source_line = {
            "traceIntegrable": "traceIntegrable : Integrable (fun x => (a x).trace) (volume.restrict V)",
            "inverseTraceIntegrable": "inverseTraceIntegrable : Integrable (fun x => ((a x)⁻¹).trace) (volume.restrict V)",
            "integrable": "integrable : Integrable φ (volume.restrict V)",
        }[field]
        before, after = r"\in L^1(V)", r"\text{ is integrable on }V"
        return (source_line in authored and old.count(before) == 1 and
                old.replace(before, after) == new)
    if declaration.endswith(".IsWeightedSmoothCore") and field == "smooth":
        before = r"C^{\infty}_{\mathbb R}(V)"
        after = r"C^{{\infty}_{(\mathbb N\cup\{\infty\})}}_{\mathbb R}(V)"
        return ("smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ V" in authored and
                old.count(before) == 1 and old.replace(before, after) == new)
    if declaration.endswith(".PolynomialSharpnessFamily"):
        expected = old
        interval = r"\varepsilon \in (0,\frac{1}{8})"
        if field in COARSE_POLYNOMIAL_INTERVAL_FIELDS:
            if (f"{field} :" not in authored or
                    "Set.Ioo (0 : ℝ) (1 / 8)" not in authored or
                    expected.count(interval) != 1):
                return False
            expected = expected.replace(interval,
                                        r"\varepsilon \in ({0}_{(\mathbb R)},\frac{1}{8})")
        if field == "positivePartHeight":
            if "Set.Ico (1 / 2 : ℝ) 1" not in authored or \
                    expected.count(r"\rho \in [\frac{1}{2},1)") != 1:
                return False
            expected = expected.replace(r"\rho \in [\frac{1}{2},1)",
                                        r"\rho \in [{\frac{1}{2}}_{(\mathbb R)},1)")
        if field == "positivePartLpBounds":
            if ("Set.Ioi (0 : ℝ)" not in authored or
                    "Set.Ioc (1 / 2 : ℝ) 1" not in authored or
                    expected.count(r"\eta \in (0,\infty)") != 1 or
                    expected.count(r"R \in (\frac{1}{2},1]") != 1 or
                    expected.count("d - 1") != 2):
                return False
            expected = expected.replace(r"\eta \in (0,\infty)",
                                        r"\eta \in ({0}_{(\mathbb R)},\infty)")
            expected = expected.replace(r"R \in (\frac{1}{2},1]",
                                        r"R \in ({\frac{1}{2}}_{(\mathbb R)},1]")
            expected = expected.replace("d - 1", r"{d}_{(\mathbb R)} - 1")
        if field == "subcriticalPowerDivergence":
            if "ν < ((↑d) - 1)" not in authored or expected.count("d - 1") != 1:
                return False
            expected = expected.replace("d - 1", r"{d}_{(\mathbb R)} - 1")
        if field in COARSE_POLYNOMIAL_INTERVAL_FIELDS or field == "subcriticalPowerDivergence":
            return expected != old and (new == expected or
                                        _physical_break_only(expected, new) or
                                        _paired_parenthesis_layout_only(expected, new))
    return False

NAVIER_TYPE_PAIR = {
    "name": "NavierStokes.GenericTupleRealization.exists_realization",
    "index": 246,
    "old": "5d50c9204b2d1d963881494881d757a6a44daf338dd076978bec3f2b6a269b29",
    "new": "315952e900d18b4109050dbf6ee33bca4ebe2b8280d28b98607eaeacd39f5203",
}

CKN_INHERITED_FIELDS = ("toNSEData", "energyRegularity", "equations",
                        "energyInequality")
CKN_SOURCE_SHA256 = "7304e00dde52607b7566d9500237c29f584efb8042b45be0c543590f40736825"
CKN_TARGET_UNPACK_TEX = {
    ("velocityTimeBound", "bindingTex"): (
        "88152f22d1ca299d2d70d61c42d327c4a653795dd2d2fc917ef78f421fa27d52",
        "2ab704a7c6758298df5955de6267ae6b9d23d7e1b9c0267685fe7c29eb534356"),
    ("velocityTimeBound", "typeTex"): (
        "32d377a9dea4537bdc6e9942bc8d0cf04575e572a98cfacddf69ab2d6f2ce662",
        "af5eb3b642cf2e601a7b08572578e267c171960b497d45dc417f80bb606feef9"),
    ("velocityMemLp", "bindingTex"): (
        "2ec483f925e9e2e5e53406cc77bc223e947cfb1684f2f5a8acf1daf1f5519c4c",
        "0fdd09a7b51d684e9562847102ab39174b79f3125fdcb73ee20bfa2d78ae9046"),
    ("velocityMemLp", "typeTex"): (
        "c8ea66d7e2931fc28c091853b7e487a693c367fe81cb07f8786c3ddef541823f",
        "00da9376460d8f1542205553176163ed51eed3d7da06d2f7f65c05f1fdf50029"),
    ("gradientMemLp", "bindingTex"): (
        "56f3e8b0c837f7ee14ea6286a347b568f494b0e6cb78ddd96a0a9eb157d81aba",
        "f7b2fc24d5b052142dd111d7d46515f5537d757960dee8b1a4a883b4cb4abc59"),
    ("gradientMemLp", "typeTex"): (
        "2931c84abedb1d20ede4ed55108a1c6bb3f193475ee81a6af537452d04a1b60f",
        "f9d809a9f56f965f9731ef1c7cbd5ce708f98e4242c008f9f8c5401610d86a5f"),
    ("pressureMemLp", "bindingTex"): (
        "62c8a76fe65ccfdad138d351393615c6696fdba00758d2063ec5c57a76c770d3",
        "7729e4f7ed32a6f98304cf9222a3cde5394794b23817a917e2a01f24381d9828"),
    ("pressureMemLp", "typeTex"): (
        "1ee743818cc21ff9cb53ba145f1a7687908301c2372e14b2da974d8cf82b4263",
        "4bafdadcf303816bd352730f2ebaba616fe59a2c74502039c3e14f0b909011c0"),
    ("forceMemLp", "bindingTex"): (
        "4e2f3aa4a38f7a84a826fec3a3c1dca7975e136d996689c6e1ff185586954559",
        "5b3423205ed12982794313228ebf25b9272254726a6da95ed527ac95adfce247"),
    ("forceMemLp", "typeTex"): (
        "b02de651c54b17bdbb83da553060ff289d94adab6eff58bcd735c83ccb0bfb53",
        "60753ded77bde66a02b196f430a593ec062c89cd199a8a65b80767f214c68e23"),
}


def _ckn_source() -> str | None:
    source = CORPUS / "analysisdefs/examples/CKN.lean"
    return source.read_text(encoding="utf-8") if \
        file_digest(source) == CKN_SOURCE_SHA256 else None


def _reviewed_ckn_root(declaration: str, old: Any, new: Any) -> bool:
    """Check complete named root strings against exact authored CKN notation."""
    if not isinstance(old, str) or not isinstance(new, str):
        return False
    authored = _ckn_source()
    if authored is None:
        return False
    changes: tuple[tuple[str, str], ...]
    if declaration == "CKNChallenge.testFunctions":
        if "[NormedSpace ℝ X]" not in authored or "[NormedSpace ℝ Y]" not in authored:
            return False
        changes = (
            (r"X\text{ is a normed }\mathbb R\text{-vector space}",
             r"(X\text{ is a normed vector space over }\mathbb R)"),
            (r"Y\text{ is a normed }\mathbb R\text{-vector space}",
             r"(Y\text{ is a normed vector space over }\mathbb R)"),
            ("inst' :", "{inst'} :"),
        )
    elif declaration == "CKNChallenge.HasWeakDerivativeOn":
        if ("[InnerProductSpace ℝ X] [CompleteSpace X]" not in authored or
                "[NormedAddCommGroup Y] [NormedSpace ℝ Y]" not in authored):
            return False
        changes = (
            ("inst' :", "{inst'} :"),
            ("inst'' :", "{inst''} :"),
            ("inst''' :", "{inst'''} :"),
            (r"Y\text{ is a normed }\mathbb R\text{-vector space}",
             r"Y\text{ is a normed vector space over }\mathbb R"),
        )
    elif declaration == "CKNChallenge.epsilonRegularityL3":
        if not all(fragment in authored for fragment in (
                "let ⟨_, _, _, u, Dₓu, p, f, _⟩ := sol.toNSEData",
                "‖u z‖ₑ ^ (3 : ℝ)", "‖p z‖ₑ ^ (3 / 2 : ℝ)",
                "‖f z‖ₑ ^ (q : ℝ)", "closure (Q (1 / 2))")):
            return False
        changes = (
            (r"D_xu_{\mathit{sol}}", r"{D_xu}_{\mathit{sol}}"),
            (r"\lvert u(z)\rvert^{3}", r"\lVert u(z)\rVert^{{3}_{(\mathbb R)}}"),
            (r"\lvert p(z)\rvert^{3 / 2}",
             r"\lvert p(z)\rvert^{{3 / 2}_{(\mathbb R)}}"),
            (r"\lvert f(z)\rvert^{q}", r"\lVert f(z)\rVert^{{q}_{(\mathbb R)}}"),
            (r"Q_{\left(\frac{1}{2}\right)}", r"Q_{1 / 2}"),
        )
    elif declaration == "CKNChallenge.epsilonRegularityGradient":
        if not all(fragment in authored for fragment in (
                "let ⟨_, _, _, u, Dₓu, p, f, _⟩ := sol.toNSEData",
                "limsup (β² Dₓu z₀) (𝓝[>] (0 : ℝ))")):
            return False
        changes = (
            (r"D_xu_{\mathit{sol}}", r"{D_xu}_{\mathit{sol}}"),
            (r"\left(\limsup_{r\downarrow 0}",
             r"\bigl(\limsup_{r\to {0}^{+}_{(\mathbb R)}}"),
            (r"\right)", r"\bigr)"),
        )
    elif declaration == "CKNChallenge.caffarelliKohnNirenberg":
        if "let ⟨_, _, _, u, Dₓu, p, f, _⟩ := sol.toNSEData" not in authored:
            return False
        changes = ((r"D_xu_{\mathit{sol}}", r"{D_xu}_{\mathit{sol}}"),)
    else:
        return False
    expected = old
    for before, after in changes:
        if expected.count(before) != 1:
            return False
        expected = expected.replace(before, after)
    return expected == new or _physical_break_only(expected, new) or \
        _paired_parenthesis_layout_only(expected, new)


def _reviewed_ckn_field(declaration: str, field: str, property_name: str,
                         old: Any, new: Any) -> bool:
    if property_name not in ("bindingTex", "typeTex") or \
            not isinstance(old, str) or not isinstance(new, str):
        return False
    authored = _ckn_source()
    if authored is None:
        return False
    if declaration == "CKNChallenge.NSEData" and field == "weakDerivative":
        if "∀ᵐ t ∂volume.restrict I" not in authored:
            return False
        before = (r"D(u(\cdot,t))=D_xu(\cdot,t)\ \text{weakly on }\Omega"
                  r"\quad\text{for a.e. }t\in I")
        after = (r"\text{For almost every }t \in I,\;\bigl["
                 r"D(u(\cdot,t))=D_xu(\cdot,t)\ \text{weakly on }\Omega\bigr]")
    elif declaration == "CKNChallenge.HasWeakDerivativeOn" and field == "integral_eq":
        if "∀ φ ∈ testFunctions ℝ U, ∀ v (y' : Y →L[ℝ] ℝ)" not in authored or \
                old.count("y'") != 3:
            return False
        before, after = "y'", "{y'}"
    elif ((declaration == "CKNChallenge.HasEnergyRegularityOn" and field == "gradientMemLp") or
          (declaration == "CKNChallenge.SolvesDistributionalNSE" and field == "momentum")):
        if 'attribute [tex_name "D_xu"] NSEData.Dxu' not in authored:
            return False
        before, after = "D_xu_{", "{D_xu}_{"
    else:
        return False
    if old.count(before) != (3 if field == "integral_eq" else 1):
        return False
    expected = old.replace(before, after)
    return new == expected or _physical_break_only(expected, new) or \
        _paired_parenthesis_layout_only(expected, new)


def _reviewed_ckn_target_unpack_field(declaration: dict, field: dict,
                                      property_name: str, old: Any, new: Any,
                                      plan_verified: bool) -> bool:
    """Pin raw bridge evidence while requiring the separately checked plan.

    The bridge's capture-time ``let`` is inspection evidence. Native and Web
    consume the plan's five context-bound field bodies instead; the plan audit
    checks each body and its binder IDs. These whole hashes stop a future raw
    bridge change from disappearing under that distinction.
    """
    if (not plan_verified or
            declaration.get("name") != "Targets.CKN.HasEnergyRegularityOn" or
            not isinstance(old, str) or not isinstance(new, str)):
        return False
    expected = CKN_TARGET_UNPACK_TEX.get((field.get("name"), property_name))
    if expected is None:
        return False
    span = declaration.get("sourceSpan", {}).get("text", "")
    return ("unpack data as ⟨_, _, _, u, Dₓu, p, f, _⟩" in span and
            f"{field['name']} :" in span and
            (digest(old.encode()), digest(new.encode())) == expected)


def _reviewed_ckn_inherited_field(declaration: str, field: str,
                                  property_name: str, old: Any, new: Any) -> bool:
    """Accept only the independently audited inherited-record display view.

    The original parent projection and all proof fields remain in the typed
    plan, checked separately by `ckn-inheritance`. This adapter changes only
    the four whole frozen field strings named in the review ledger.
    """
    if (declaration != "CKNChallenge.LocalWeakNSESolution" or
            field not in CKN_INHERITED_FIELDS or
            property_name not in ("nameTex", "bindingTex", "typeTex") or
            not isinstance(old, str) or not isinstance(new, str)):
        return False
    source = CORPUS / "analysisdefs/examples/CKN.lean"
    if digest(source.read_bytes()) != \
            "7304e00dde52607b7566d9500237c29f584efb8042b45be0c543590f40736825":
        return False
    authored = source.read_text(encoding="utf-8")
    if ("structure LocalWeakNSESolution" not in authored or
            "extends NSEData Ω I" not in authored or
            "energyRegularity :" not in authored or
            "equations :" not in authored or
            "energyInequality :" not in authored):
        return False
    expected = old.replace(r"\mathit{toNSEData}", "(u,D_xu,p,f)").replace(
        r"\mathsf{Data}(\Omega, I)", r"\mathsf{Data}(\Omega,\allowbreak I)")
    return new == expected and new != old


def _reviewed_navier_field(declaration: str, field: str, property_name: str,
                           old: Any, new: Any) -> bool:
    expected = REVIEWED_NAVIER_FIELDS.get((declaration, field, property_name))
    if expected is None or old != expected[0] or not (
            new == expected[1] or
            field == "opening_pos" and _physical_break_only(expected[1], new)):
        return False
    source = ROOT / "tests/corpus/projects/analysisdefs/AnalysisDefsTargets/NavierStokes.lean"
    frozen_sha = "fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca"
    data = source.read_bytes()
    if digest(data) != frozen_sha:
        return False
    authored = data.decode("utf-8")
    return ("structure ReferenceCone (F : ℝ) (g : Plane) : Prop where" in authored and
            "theta_neg : g 0 < 0" in authored and
            "opening_pos : 0 < 2 * F * g 0 + ‖g‖ ^ 2" in authored)


def _canonical_digest(value: Any) -> str:
    return digest(json.dumps(value, ensure_ascii=False, sort_keys=True,
                             separators=(",", ":")).encode("utf-8"))


def _exact_review_ledger(target: str) -> dict[str, dict]:
    """Read exact, source-pinned text reviews; missing/malformed data approves nothing."""
    path = CORPUS / "adaptations" / f"{target}-visible-review.json"
    if not path.is_file():
        return {"fields": {}, "roots": {}}
    try:
        data = read_json(path)
        if data.get("schema") != 1 or data.get("target") != target:
            return {"fields": {}, "roots": {}}
        fields, roots = {}, {}
        for row in data.get("fields", []):
            key = (row["index"], row["declaration"], row["fieldIndex"], row["field"])
            if key in fields:
                return {"fields": {}, "roots": {}}
            fields[key] = row
        for row in data.get("roots", []):
            key = (row["index"], row["declaration"], row["property"])
            if key in roots:
                return {"fields": {}, "roots": {}}
            roots[key] = row
        return {"fields": fields, "roots": roots}
    except (OSError, AttributeError, KeyError, TypeError, ValueError,
            json.JSONDecodeError):
        return {"fields": {}, "roots": {}}


def _reviewed_field_pair(ledger: dict, index: int, declaration: dict,
                         field_index: int, field: dict, property_name: str,
                         old: Any, new: Any) -> bool:
    """Accept one reviewed whole-field pair only with its typed/source evidence."""
    if not isinstance(old, str) or not isinstance(new, str):
        return False
    key = (index, declaration.get("name"), field_index, field.get("name"))
    row = ledger.get("fields", {}).get(key)
    if row is None or not isinstance(declaration.get("sourceSpan"), dict) or \
            not isinstance(field.get("type"), dict):
        return False
    pairs = row.get("pairs")
    if not isinstance(pairs, dict):
        return False
    pair = pairs.get(property_name)
    return (isinstance(pair, dict) and row.get("fieldId") == field.get("id") and
            row.get("sourceSpanSha256") == _canonical_digest(declaration["sourceSpan"]) and
            row.get("declarationLeanTypeSha256") ==
            _canonical_digest(declaration.get("leanType")) and
            row.get("typedFieldSha256") == _canonical_digest(field["type"]) and
            pair.get("oldSha256") == digest(old.encode("utf-8")) and
            pair.get("newSha256") == digest(new.encode("utf-8")))


def _reviewed_root_pair(ledger: dict, index: int, declaration: dict,
                        property_name: str, old: Any, new: Any) -> bool:
    if property_name not in ("typeTex", "definitionTex") or \
            not isinstance(old, str) or not isinstance(new, str):
        return False
    row = ledger.get("roots", {}).get((index, declaration.get("name"), property_name))
    node = declaration.get("type" if property_name == "typeTex" else "definition")
    if row is None or not isinstance(declaration.get("sourceSpan"), dict) or \
            not isinstance(node, dict):
        return False
    return (row.get("sourceSpanSha256") == _canonical_digest(declaration["sourceSpan"]) and
            row.get("declarationLeanTypeSha256") ==
            _canonical_digest(declaration.get("leanType")) and
            row.get("typedRootSha256") == _canonical_digest(node) and
            row.get("oldSha256") == digest(old.encode("utf-8")) and
            row.get("newSha256") == digest(new.encode("utf-8")))


def _reviewed_navier_fallback(declaration: dict, field: dict,
                              old: Any, new: Any) -> bool:
    """Authorize only three complete, source-backed fallback replacements."""
    name, field_name = declaration.get("name"), field.get("name")
    approval = REVIEWED_NAVIER_FALLBACKS.get((name, field_name))
    if approval is None or not isinstance(old, str) or not isinstance(new, str):
        return False
    old_sha, new_sha, fragments = approval
    source = CORPUS / "projects/analysisdefs/AnalysisDefsTargets/NavierStokes.lean"
    if file_digest(source) != \
            "fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca":
        return False
    span = declaration.get("sourceSpan", {}).get("text", "")
    expression = field.get("type", {})
    fallback = expression.get("leanSource", "")
    return (digest(old.encode()) == old_sha and digest(new.encode()) == new_sha and
            all(fragment in span for fragment in fragments) and
            isinstance(fallback, str) and bool(fallback) and "⋯" not in fallback and
            r"\LeanCode" in new and r"\PrintUnsupported" not in new and
            r"\char8943{}" not in new and
            (field_name != "mixed_error" or
             fallback.count("d.coefficients.epsilon_pos") == 2))


def _reviewed_navier_origin(declaration: dict, field: dict,
                            old: Any, new: Any) -> bool:
    if (declaration.get("name") != "NavierStokes.PaperLocalization.Cutoffs" or
            field.get("name") != "origin_mem" or
            not isinstance(old, str) or not isinstance(new, str)):
        return False
    source = CORPUS / "projects/analysisdefs/AnalysisDefsTargets/NavierStokes.lean"
    return (file_digest(source) ==
            "fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca" and
            "origin_mem : (0 : Space) ∈ U" in
            declaration.get("sourceSpan", {}).get("text", "") and
            old == r"0_{(\mathbb{R}^3)} \in U" and
            new == r"{0}_{(\mathbb{R}^3)} \in U")


def _reviewed_navier_typed_field(declaration: dict, field: dict,
                                 old: Any, new: Any) -> bool:
    """Compare only named typed markers with their exact authored origin."""
    if not isinstance(old, str) or not isinstance(new, str):
        return False
    source_path = CORPUS / "projects/analysisdefs/AnalysisDefsTargets/NavierStokes.lean"
    if file_digest(source_path) != \
            "fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca":
        return False
    authored = source_path.read_text(encoding="utf-8")
    span = declaration.get("sourceSpan", {}).get("text", "")
    name, field_name = declaration.get("name"), field.get("name")
    replacements: tuple[tuple[str, str], ...]
    if name == "NavierStokes.ClosedIntervalMomentRepair.Data" and field_name in (
            "hB", "hA", "hd"):
        if ("private theorem interval_pos : (-1 : ℝ) < 1" not in authored or
                "attribute [tex_expand] I" not in authored or
                f"{field_name} : ContDiffOn ℝ ∞" not in span):
            return False
        replacements = ((r"[ - 1,1]", r"[{ - 1}_{(\mathbb R)},1]"),)
    elif name == "NavierStokes.GlobalSlowProfiles.Regular" and field_name == "smooth":
        if ("abbrev region (S : Set ℝ) := (univ : Set ℝ) ×ˢ S" not in authored or
                "smooth : Smooth S f" not in span):
            return False
        replacements = ((r"\mathbb R\times S",
                         r"{\mathbb R}_{(\mathcal P(\mathbb R))}\times S"),)
    elif name == "NavierStokes.GenericTupleRealization.Result" and field_name in (
            "tends", "smooth_velocity"):
        if f"{field_name} :" not in span or "(a j : ℝ)" not in span:
            return False
        replacements = (("a(j)", r"{a(j)}_{(\mathbb R)}"),)
    elif name == "NavierStokes.MixedDiagonalSchedule.ThreeSmoothSums" and \
            field_name in ("potential", "direct", "pressure"):
        if f"{field_name} : ContDiffOn ℝ ∞" not in span or \
                f"(a j : ℝ)) (PhysicalWaveSum.physicalQ h) " not in span:
            return False
        replacements = (("a(j)", r"{a(j)}_{(\mathbb R)}"),)
    elif name == "NavierStokes.ReferenceUniformStocks.Choice" and field_name == "δ_lt" or \
            name == "NavierStokes.NominalProfile.Controls" and field_name == "referenceWidth_small":
        if ("def rampLimit : ℝ := Real.log (41 / 40 : ℝ)" not in authored or
                f"{field_name} :" not in span):
            return False
        replacements = ((r"\frac{41}{40}", r"{\frac{41}{40}}_{(\mathbb R)}"),)
    elif name == "NavierStokes.PaperModulation.NominalHypotheses" and field_name == "h_range":
        if "h_range : h ∈ Ioo (0 : ℝ) (1 / 100)" not in span:
            return False
        replacements = ((r"h \in (0,\frac{1}{100})",
                         r"h \in ({0}_{(\mathbb R)},\frac{1}{100})"),)
    elif name == "NavierStokes.BasePhaseGeometry.LargeBand" and field_name == "carrier":
        return ("def carrierFrequency (ε : ℝ) : ℕ := ⌈ε ^ (-(1 / 2 : ℝ))⌉₊" in authored and
                "carrier : ChartScales.S n ^ 2 / (ChartScales.carrier h n : ℝ) ≤ 1" in span and
                digest(old.encode()) ==
                "dd143cdb0de1ac869f13b06443e8d2ee4b29fb96f10d06e9a3c6cc9f8098c0f8" and
                digest(new.encode()) ==
                "d42d1a977c1b611bee83dad56ec003cbf58f279279609376d294d8e1c962f5f5")
    elif name == "NavierStokes.PaperModulation.Construction" and field_name in (
            "A_smooth", "B_smooth"):
        if f"{field_name} : ContDiffOn ℝ ∞" not in span or \
                "((Ici (0 : ℝ) ×ˢ J) ×ˢ (univ : Set ℝ))" not in span:
            return False
        hashes = {
            "A_smooth": (
                "8fc380064d207f803bbf63f646999dad3b7455645d2ad5998ad8d211793dbe0a",
                "dd4dc979f07f11c9ff136b86772cfcb17b303bb16e6f701826bb5a28a53ab383"),
            "B_smooth": (
                "ea1f7544e02d0090765056cef56ffe2a8ac0ed76061975287178ef2362a391d7",
                "fd0a76b48a4a3c0590705bff883edca640da0682a1457eb438705e018cc53dfb"),
        }
        return (digest(old.encode()), digest(new.encode())) == hashes[field_name]
    else:
        return False
    expected = old
    for before, after in replacements:
        if expected.count(before) != 1:
            return False
        expected = expected.replace(before, after)
    if name in ("NavierStokes.ReferenceUniformStocks.Choice",
                "NavierStokes.NominalProfile.Controls"):
        return expected == new or _physical_break_only(expected, new)
    return expected == new


def _comma_break_only(old: Any, new: Any) -> bool:
    """Accept only newly inserted TeX line-break hints directly after commas.

    The exact original character/control-sequence stream must otherwise be
    unchanged. This does not normalize grouping, symbols, names, operands,
    source text or authored non-comma break positions.
    """
    if not isinstance(old, str) or not isinstance(new, str) or old == new:
        return False
    before = after = additions = 0
    hint = r"\allowbreak"
    while after < len(new):
        if (new.startswith(hint, after) and after > 0 and new[after - 1] == "," and
                not old.startswith(hint, before)):
            after += len(hint)
            additions += 1
        elif before < len(old) and old[before] == new[after]:
            before += 1
            after += 1
        else:
            return False
    return before == len(old) and additions > 0


def _physical_break_only(old: Any, new: Any) -> bool:
    r"""Accept only new comma or product break hints with all other bytes exact.

    The multiplication hint must immediately follow an unchanged ``\cdot``
    token, including its thin-space command. This is a physical line break,
    never an operand, operator, grouping, or source-text normalization.
    """
    if not isinstance(old, str) or not isinstance(new, str) or old == new:
        return False
    before = after = additions = 0
    comma_hint = r"\allowbreak"
    product = r"\cdot"
    product_hint = r"\allowbreak\;"
    while after < len(new):
        if (new.startswith(product_hint, after) and
                old[max(0, before - len(product)):before] == product and
                (before == len(old) or not old[before].isalpha()) and
                not old.startswith(product_hint, before)):
            after += len(product_hint)
            additions += 1
        elif (new.startswith(comma_hint, after) and before > 0 and
              old[before - 1] == "," and not old.startswith(comma_hint, before)):
            after += len(comma_hint)
            additions += 1
        elif before < len(old) and old[before] == new[after]:
            before += 1
            after += 1
        else:
            return False
    return before == len(old) and additions > 0


def _paired_parenthesis_layout_only(old: Any, new: Any) -> bool:
    r"""Allow only matched ``\left( … \right)`` to ``\Bigl( … \Bigr)``.

    The scanner also permits the exact comma/product hints. All delimiter
    glyphs, nesting, math symbols, operands and other bytes must match.
    """
    if not isinstance(old, str) or not isinstance(new, str) or old == new:
        return False
    left, right = r"\left(", r"\right)"
    big_left, big_right = r"\Bigl(", r"\Bigr)"
    comma_hint, product, product_hint = r"\allowbreak", r"\cdot", r"\allowbreak\;"
    before = after = replacements = 0
    stack: list[bool] = []
    while after < len(new):
        if old.startswith(left, before):
            changed = new.startswith(big_left, after)
            if changed:
                before += len(left)
                after += len(big_left)
                replacements += 1
            elif new.startswith(left, after):
                before += len(left)
                after += len(left)
            else:
                return False
            stack.append(changed)
        elif old.startswith(right, before):
            if not stack:
                return False
            changed = stack.pop()
            token = big_right if changed else right
            if not new.startswith(token, after):
                return False
            before += len(right)
            after += len(token)
        elif (new.startswith(product_hint, after) and
              old[max(0, before - len(product)):before] == product and
              (before == len(old) or not old[before].isalpha()) and
              not old.startswith(product_hint, before)):
            after += len(product_hint)
        elif (new.startswith(comma_hint, after) and before > 0 and
              old[before - 1] == "," and not old.startswith(comma_hint, before)):
            after += len(comma_hint)
        elif before < len(old) and old[before] == new[after]:
            before += 1
            after += 1
        else:
            return False
    return before == len(old) and not stack and replacements > 0


def _strip_product_hints(value: str) -> str | None:
    """Remove only valid standalone product hints for a pinned body hash."""
    token = r"\cdot\allowbreak\;"
    before = after = 0
    parts = []
    while (after := value.find(token, before)) >= 0:
        end = after + len(token)
        if end < len(value) and value[end].isalpha():
            return None
        parts.append(value[before:after])
        parts.append(r"\cdot")
        before = end
    if not parts:
        return value
    parts.append(value[before:])
    return "".join(parts)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_digest(path: Path) -> str:
    hashed = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            hashed.update(chunk)
    return hashed.hexdigest()


def _navier_type_certificate(path: Path, index: int, name: str,
                             old: Any, new: Any) -> tuple[str, str]:
    """Verify the exact kernel-proved old/current type pair and its inputs.

    The independent checker elaborates both strings and tests the compiled
    theorem type = current type = old type with a false-equality control. A
    cached report only applies while its JSON inputs and compiled import retain
    the reported hashes; no syntactic `Finset.univ` normalization is used.
    """
    report_path = ROOT / "output/acceptance/fidelity-navier-type.json"
    if not report_path.is_file():
        return "blocked", f"Missing independent kernel certificate {report_path}"
    historical_path = EXPECTED / "navier-stokes.presentation.json"
    compiled_path = ROOT / ".local/build/lib/lean/AnalysisDefsTargets/NavierStokes.olean"
    checker_path = ROOT / "tests/fidelity/check_navier_type.py"
    kernel_path = ROOT / "tests/fidelity/Kernel.lean"
    if not compiled_path.is_file():
        return "blocked", f"Missing compiled Navier theorem {compiled_path}"
    try:
        report = read_json(report_path)
        if not isinstance(report, dict):
            raise ValueError("Certificate is not an object")
        kernel = report.get("kernel")
        if not isinstance(kernel, dict):
            raise ValueError("Certificate has no kernel result")
        expected = NAVIER_TYPE_PAIR
        expected_checks = [
            {"declaration": expected["name"],
             "reference": "LeanPrintFidelity.NavierType.current",
             "typeKernelChecked": True},
            {"declaration": "LeanPrintFidelity.NavierType.current",
             "reference": "LeanPrintFidelity.NavierType.historical",
             "typeKernelChecked": True},
        ]
        expected_repairs = [
            {"printed": "(↑⊤)", "source": "∞", "occurrencesPerType": 6},
            {"printed": "↑k", "source": "(k : ℝ)", "occurrencesPerType": 1},
            {"printed": "↑(a j)", "source": "(a j : ℝ)", "occurrencesPerType": 2},
        ]
        checks = (
            report.get("contract") == "Navier-index246-exact-kernel-type-v1",
            report.get("status") == "pass", report.get("exitCode") == 0,
            report.get("declaration") == expected["name"],
            report.get("index") == expected["index"],
            index == expected["index"], name == expected["name"],
            isinstance(old, str) and digest(old.encode()) == expected["old"],
            isinstance(new, str) and digest(new.encode()) == expected["new"],
            report.get("historicalTypeSha256") == expected["old"],
            report.get("currentTypeSha256") == expected["new"],
            report.get("historicalJsonSha256") == file_digest(historical_path),
            report.get("currentJsonSha256") == file_digest(path),
            report.get("compiledImportSha256") == file_digest(compiled_path),
            report.get("checkerSourceSha256") == file_digest(checker_path),
            report.get("kernelHelperSha256") == file_digest(kernel_path),
            report.get("elaborationParseRepair") == expected_repairs,
            report.get("toolchain") == (ROOT / "lean-toolchain").read_text().strip(),
            kernel.get("status") == "pass",
            kernel.get("negativeControlRejected") is True,
            kernel.get("typeEqualities") == 2,
            kernel.get("checks") == expected_checks,
        )
        if not all(checks):
            return "fail", "Exact Navier type pair or kernel certificate inputs differ"
    except (OSError, TypeError, ValueError, json.JSONDecodeError) as exc:
        return "fail", f"Invalid Navier type certificate: {exc}"
    return "pass", "Compiled theorem, current export and frozen type are kernel-equal"


def read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def iter_json_array(path: Path, key: str):
    """Decode one top-level JSON array member at a time.

    A full Navier legacy export is over 100 MB; materializing every nested
    expression at once uses several GB. This keeps only the source string and
    one declaration object live while retaining the standard JSON decoder's
    exact Unicode and escape handling. It deliberately rejects missing or
    non-array keys rather than treating them as empty inventories.
    """
    source = path.read_text(encoding="utf-8")
    decoder = json.JSONDecoder()
    length = len(source)
    def whitespace(index: int) -> int:
        while index < length and source[index].isspace():
            index += 1
        return index
    def finish_object(index: int) -> None:
        """Validate the remainder after the streamed array, if any."""
        while True:
            index = whitespace(index)
            if index < length and source[index] == "}":
                if whitespace(index + 1) != length:
                    raise ValueError("Trailing data after top-level JSON object")
                return
            if index >= length or source[index] != ",":
                raise ValueError("Malformed top-level JSON object after array")
            name, index = decoder.raw_decode(source, whitespace(index + 1))
            if not isinstance(name, str) or name == key:
                raise ValueError("Invalid or repeated top-level JSON key")
            index = whitespace(index)
            if index >= length or source[index] != ":":
                raise ValueError("Malformed top-level JSON member after array")
            _, index = decoder.raw_decode(source, whitespace(index + 1))
    index = whitespace(0)
    if index >= length or source[index] != "{":
        raise ValueError("Expected top-level JSON object")
    index += 1
    while True:
        index = whitespace(index)
        if index >= length or source[index] == "}":
            raise KeyError(f"Missing top-level {key!r} array")
        property_name, index = decoder.raw_decode(source, index)
        if not isinstance(property_name, str):
            raise ValueError("Top-level JSON key is not text")
        index = whitespace(index)
        if index >= length or source[index] != ":":
            raise ValueError("Malformed top-level JSON member")
        index = whitespace(index + 1)
        if property_name == key:
            if index >= length or source[index] != "[":
                raise ValueError(f"Top-level {key!r} is not an array")
            index += 1
            while True:
                index = whitespace(index)
                if index >= length:
                    raise ValueError(f"Unterminated {key!r} array")
                if source[index] == "]":
                    finish_object(index + 1)
                    return
                value, index = decoder.raw_decode(source, index)
                yield value
                index = whitespace(index)
                if index < length and source[index] == ",":
                    index += 1
                    continue
                if index < length and source[index] == "]":
                    finish_object(index + 1)
                    return
                raise ValueError(f"Malformed {key!r} array")
        _, index = decoder.raw_decode(source, index)
        index = whitespace(index)
        if index < length and source[index] == ",":
            index += 1
            continue
        if index < length and source[index] == "}":
            raise KeyError(f"Missing top-level {key!r} array")
        raise ValueError("Malformed top-level JSON object")


def manifest_rows() -> list[dict]:
    manifest = read_json(MANIFEST)
    return [row for group in ("sourceFiles", "testFiles", "outputArtifacts",
                              "licenseFiles", "semanticSnapshots") for row in manifest[group]]


def snapshot(target: str) -> dict:
    return read_json(EXPECTED / f"{target}.presentation.json")


def source_map() -> dict[str, Path]:
    result: dict[str, Path] = {}
    for row in read_json(MANIFEST)["sourceFiles"]:
        copied = ROOT / row["corpusPath"]
        for key in ("source", "relativeSource"):
            if key in row:
                result[row[key]] = copied
    return result


class CorpusTests(unittest.TestCase):
    def test_pinned_manifest_has_the_full_target_set(self) -> None:
        manifest = read_json(MANIFEST)
        self.assertEqual(manifest["schema"], 1)
        self.assertEqual(set(manifest["expectations"]), {f"{name}.json" for name in TARGETS})
        self.assertEqual({Path(row["expectedPath"]).stem.replace(".presentation", "")
                          for row in manifest["semanticSnapshots"]}, set(TARGETS))
        self.assertGreaterEqual(len(manifest["sourceFiles"]), 130)
        self.assertGreaterEqual(len(manifest["testFiles"]), 60)
        rows = manifest["testFiles"]
        def selected(repository: str, suffix: str) -> list[dict]:
            return [row for row in rows if row["repository"] == repository and
                    row["relativeSource"].endswith(suffix)]
        self.assertEqual(len(selected("analysisdefs", ".lean")), 35)
        self.assertEqual(len(selected("analysisdefs", ".py")), 8)
        self.assertEqual(sum(row.get("assertionCount", 0) for row in
                             selected("analysisdefs", ".py")), 78)
        self.assertEqual(sum(row.get("assertionCount", 0) for row in
                             selected("analysisdefs", ".lean")), 250)
        self.assertEqual(len(selected("liveverso", ".ts")), 21)
        self.assertEqual(sum(row.get("assertionCount", 0) for row in
                             selected("liveverso", ".ts")), 65)

    def test_copied_fixture_bytes_and_licenses(self) -> None:
        missing: list[str] = []
        corrupt: list[str] = []
        checked: set[str] = set()
        for row in manifest_rows():
            rel = row.get("corpusPath") or row.get("goldenPath") or row.get("expectedPath")
            if not rel or rel in checked:
                continue
            checked.add(rel)
            path = ROOT / rel
            if not path.is_file():
                missing.append(rel)
                continue
            data = path.read_bytes()
            if len(data) != row["bytes"] or digest(data) != row["sha256"]:
                corrupt.append(rel)
        self.assertEqual(missing, [], "Missing pinned fixture files")
        self.assertEqual(corrupt, [], "Fixture bytes differ from captured manifest")
        self.assertGreaterEqual(len(checked), 175)

    def test_semantic_snapshots_are_independent_and_consistent(self) -> None:
        manifest = read_json(MANIFEST)
        for target in TARGETS:
            with self.subTest(target=target):
                expected = snapshot(target)
                counts = manifest["expectations"][f"{target}.json"]
                self.assertEqual(expected["schema"], 1)
                self.assertEqual(expected["declarations"], counts["declarations"])
                self.assertEqual(expected["structureFields"], counts["structureFields"])
                self.assertEqual(expected["proofPlaceholders"], counts.get("proofPlaceholders", 0))
                self.assertEqual(len(expected["entries"]), counts["declarations"])
                self.assertEqual(sum(len(e["fields"]) for e in expected["entries"]),
                                 counts["structureFields"])
                self.assertEqual(sum(bool(e["hasSorry"]) for e in expected["entries"]),
                                 counts.get("proofPlaceholders", 0))
                names = [e["name"] for e in expected["entries"]]
                # Anonymous notation entries and repeated imported selections
                # are intentional. Order and multiplicity are both significant.
                self.assertTrue(all(isinstance(name, str) and name for name in names))
                self.assertTrue(all(e["leanType"] is not None for e in expected["entries"]))

    def test_transport_hash_adapter_does_not_hide_math_or_authored_assets(self) -> None:
        frozen = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-expressions.json")
        self.assertEqual(len(frozen["declarations"]), snapshot("ckn-expressions")["declarations"])
        with tempfile.TemporaryDirectory(prefix="leanprint-parity-probe-") as temporary:
            path = Path(temporary) / "candidate.json"
            augmented = json.loads(json.dumps(frozen))
            expr = augmented["declarations"][0]["type"]
            self.assertIn("tex", expr)
            expr["references"] = ["transport-id"]
            expr["fragments"] = [{"kind": "text", "tex": expr["tex"]}]
            path.write_text(json.dumps(augmented), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[0]["status"], "pass")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[1]["status"], "pass")
            expr["tex"] += "+1"
            path.write_text(json.dumps(augmented), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[0]["status"], "fail")
            expr["tex"] = frozen["declarations"][0]["type"]["tex"]
            expr["fragments"] = [{"kind": "fallback", "tex": expr["tex"],
                                  "generatedLean": "different visible fallback"}]
            path.write_text(json.dumps(augmented), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[1]["status"], "blocked")
            expr["fragments"] = [{"kind": "text", "tex": expr["tex"]}]
            augmented["declarations"][0]["htmlMacros"] = {
                "authored": {"tex": "visible macro", "references": ["author choice"],
                             "fragments": [{"kind": "text", "tex": "visible macro"}]}}
            path.write_text(json.dumps(augmented), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[1]["status"], "blocked")

    def test_reference_proof_enrichment_is_checked_independently(self) -> None:
        frozen = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-reference.json")
        proofs = {entry["name"]: bool(entry["hasSorry"])
                  for entry in snapshot("ckn-expressions")["entries"]}
        with tempfile.TemporaryDirectory(prefix="leanprint-reference-probe-") as temporary:
            path = Path(temporary) / "reference.json"
            for entry in frozen["declarations"]:
                entry["hasSorry"] = proofs.get(entry["name"], False)
            path.write_text(json.dumps(frozen), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-reference")[0]["status"], "pass")
            self.assertEqual(_compare_legacy(path, "ckn-reference")[1]["status"], "pass")
            frozen["declarations"][0]["hasSorry"] = True
            path.write_text(json.dumps(frozen), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-reference")[0]["status"], "fail")

    def test_reference_literal_source_adapter_has_one_exact_named_edit(self) -> None:
        frozen = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-reference.json")
        declarations = frozen["declarations"]
        self.assertEqual(declarations[11]["name"], "CKNChallenge.NSEData")
        declarations[11]["source"] = declarations[11]["source"].replace(
            'tex "Navier–Stokes data", ', "", 1)
        for entry in declarations[12:]:
            entry["line"] += 1
            entry["endLine"] += 1
        with tempfile.TemporaryDirectory(prefix="leanprint-reference-source-") as temporary:
            path = Path(temporary) / "reference.json"
            path.write_text(json.dumps(frozen), encoding="utf-8")
            self.assertEqual(_compare_reference_literal(path)["status"], "pass")
            declarations[12]["source"] += "\n-- unexpected change"
            path.write_text(json.dumps(frozen), encoding="utf-8")
            self.assertEqual(_compare_reference_literal(path)["status"], "fail")

    def test_source_spans_must_name_a_pinned_fixture(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanprint-unpinned-source-") as temporary:
            source = Path(temporary) / "untracked.lean"
            source.write_text("theorem fabricated : True := trivial", encoding="utf-8")
            plan = {"sourceSpan": {"file": str(source), "startByte": 0,
                                   "endByte": 7, "text": "theorem"}}
            self.assertEqual(_source_integrity(plan, "ckn-expressions")["status"], "fail")

    def test_migration_span_must_cover_original_and_named_edit_bytes(self) -> None:
        metadata = {
            "unchangedRanges": [
                {"generatedStartByte": 0, "generatedEndByte": 3,
                 "originalStartByte": 0, "originalEndByte": 3},
                {"generatedStartByte": 5, "generatedEndByte": 8,
                 "originalStartByte": 3, "originalEndByte": 6}],
            "edits": [{"generatedStartByte": 3, "generatedEndByte": 5,
                       "replacement": "XY", "kind": "fixture-edit"}],
        }
        self.assertTrue(_migration_span_matches(1, 7, "bcXYde", b"abcXYdef",
                                                b"abcdef", metadata))
        self.assertFalse(_migration_span_matches(1, 7, "bcXYde", b"abcXYdef",
                                                 b"abZdef", metadata))
        metadata["edits"][0]["replacement"] = "XZ"
        self.assertFalse(_migration_span_matches(1, 7, "bcXYde", b"abcXYdef",
                                                 b"abcdef", metadata))

    def test_available_legacy_export_is_audited_before_plan_exists(self) -> None:
        source = CORPUS / "golden/analysisdefs/output/pdf/ckn-reference.json"
        with tempfile.TemporaryDirectory(prefix="leanprint-incomplete-target-") as temporary:
            folder = Path(temporary) / "ckn-reference"
            folder.mkdir()
            (folder / "legacy.json").write_bytes(source.read_bytes())
            rows = [row for row in check_generated(Path(temporary))
                    if row.get("target") == "ckn-reference"]
            statuses = {(row["gate"], row["status"]) for row in rows}
            self.assertIn(("legacy-visible-text", "pass"), statuses)
            self.assertIn(("legacy-wire-diagnostic", "pass"), statuses)
            self.assertIn(("plan-export", "blocked"), statuses)

    def test_coverage_cannot_hide_a_missing_planned_occurrence(self) -> None:
        names = [entry["name"] for entry in snapshot("ckn-reference")["entries"]]
        selected = [{"key": f"selection/{i}", "declarationId": name,
                     "disposition": "render", "reason": None}
                    for i, name in enumerate(names)]
        declarations = [{"id": name, "occurrenceKey": f"occurrence/{i}",
                         "selectionKey": f"selection/{i}"}
                        for i, name in enumerate(names)]
        rendered = [{"declarationId": row["id"], "occurrenceKey": row["occurrenceKey"],
                     "selectionKey": row["selectionKey"]} for row in declarations]
        plan = {"declarations": declarations,
                "coverage": {"version": 1, "selectionKnown": True,
                             "accountingComplete": True, "selected": selected,
                             "rendered": rendered, "fallback": [], "unavailable": [],
                             "omitted": [],
                             "counts": {"selected": len(selected), "rendered": len(rendered),
                                        "fallback": 0, "unavailable": 0, "omitted": 0}},
                "diagnostics": {"version": 1, "entries": []}}
        self.assertEqual(_compare_coverage(plan, "ckn-reference")["status"], "pass")
        plan["coverage"]["rendered"] = rendered[:-1]
        plan["coverage"]["counts"]["rendered"] -= 1
        self.assertEqual(_compare_coverage(plan, "ckn-reference")["status"], "fail")

    def test_full_frozen_definition_body_is_an_independent_oracle(self) -> None:
        original = CORPUS / "golden/analysisdefs/output/pdf/ckn-expressions.json"
        with tempfile.TemporaryDirectory(prefix="leanprint-body-oracle-") as temporary:
            path = Path(temporary) / "legacy.json"
            path.write_bytes(original.read_bytes())
            self.assertEqual(_compare_frozen_bodies(path, "ckn-expressions")["status"], "pass")
            changed = read_json(path)
            changed["declarations"][0]["definition"]["body"]["tex"] += "+1"
            path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            self.assertEqual(_compare_frozen_bodies(path, "ckn-expressions")["status"], "fail")

    def test_source_reviewed_body_deltas_are_whole_string_exact(self) -> None:
        original = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-expressions.json")
        entry = next(entry for entry in original["declarations"] if
                     entry["name"] == "CKNChallenge.SatisfiesLocalEnergyInequality")
        prior = entry["definition"]["body"]["tex"]
        self.assertEqual(prior.count("D_xu_{"), 2)
        self.assertEqual(prior.count("\\lvert u_{\\mathit{data}}(z)\\rvert"), 2)
        entry["definition"]["body"]["tex"] = (
            prior.replace("D_xu_{", "{D_xu}_{")
                 .replace("\\lvert u_{\\mathit{data}}(z)\\rvert",
                          "\\lVert u_{\\mathit{data}}(z)\\rVert"))
        with tempfile.TemporaryDirectory(prefix="leanprint-reviewed-body-") as temporary:
            path = Path(temporary) / "legacy.json"
            path.write_text(json.dumps(original, ensure_ascii=False), encoding="utf-8")
            checked = _compare_frozen_bodies(path, "ckn-expressions")
            self.assertEqual(checked["status"], "pass", checked)
            self.assertEqual(checked["reviewedBodyDeltas"],
                             ["CKNChallenge.SatisfiesLocalEnergyInequality"])
            entry["definition"]["body"]["tex"] += "\\,"
            path.write_text(json.dumps(original, ensure_ascii=False), encoding="utf-8")
            self.assertEqual(_compare_frozen_bodies(path, "ckn-expressions")["status"], "fail")

    def test_wire_diagnostic_cannot_override_migration_fidelity(self) -> None:
        target = "ckn-reference"
        names = ("legacy-visible-text", "frozen-definition-bodies",
                 "navier-mixed-error-fallback", "plan-contract",
                 "selection-coverage", "document-inventory", "declaration-order",
                 "source-semantics", "source-provenance", "renderer-trace",
                 "reference-source-literal-parity")
        rows = [issue(name, "pass", "independent evidence", target) for name in names]
        rows.extend(issue("generated-output", "pass", "artifact", target) for _ in range(4))
        wire = issue("legacy-wire-diagnostic", "blocked", "new wire fields", target)
        wire.update(diagnosticOnly=True, logicalMismatchCount=0,
                    logicalOldHashMatches=0)
        rows.append(wire)
        self.assertEqual(_migration_fidelity(rows, target)["status"], "pass")
        rows[0]["status"] = "fail"
        self.assertEqual(_migration_fidelity(rows, target)["status"], "fail")

    def test_streamed_declaration_reader_preserves_unicode_and_order(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanprint-stream-json-") as temporary:
            path = Path(temporary) / "sample.json"
            path.write_text(json.dumps({"title": "Ω", "declarations":
                                        [{"name": "α", "tex": "\\mathbb R"},
                                         {"name": "β", "tex": "∞"}],
                                        "assets": {}}, ensure_ascii=False), encoding="utf-8")
            self.assertEqual([row["name"] for row in iter_json_array(path, "declarations")],
                             ["α", "β"])
            self.assertEqual(list(iter_json_array(path, "declarations"))[1]["tex"], "∞")
            with self.assertRaises(KeyError):
                list(iter_json_array(path, "missing"))
            path.write_text(path.read_text(encoding="utf-8") + " unexpected", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Trailing data"):
                list(iter_json_array(path, "declarations"))

    def test_contract_v2_blocks_are_the_only_declaration_index(self) -> None:
        first = {"id": "A", "occurrenceKey": "a"}
        second = {"id": "B", "occurrenceKey": "b"}
        blocks = [{"kind": "section", "children": [
            {"kind": "declaration", "value": first},
            {"kind": "group", "children": [{"kind": "declaration", "value": second}]}]}]
        self.assertEqual(_plan_declarations({"contractVersion": 2, "blocks": blocks}),
                         [first, second])
        with self.assertRaisesRegex(ValueError, "must not duplicate"):
            _plan_declarations({"contractVersion": 2, "blocks": blocks,
                                "declarations": [first, second]})
        with self.assertRaisesRegex(ValueError, "disagrees"):
            _plan_declarations({"contractVersion": 1, "blocks": blocks,
                                "declarations": [second, first]})
        attached = [{"kind": "section", "children": [
            {"kind": "attachedDeclarations", "owner": first,
             "attachments": [{"caption": "Underlying structure", "declaration": second}]}]}]
        for version in (4, 5, 6):
            self.assertEqual(_plan_declarations({"contractVersion": version, "blocks": attached}),
                             [first, second])
            with self.assertRaisesRegex(ValueError, "must not duplicate"):
                _plan_declarations({"contractVersion": version, "blocks": attached,
                                    "declarations": [first, second]})
        with self.assertRaisesRegex(ValueError, "attachment"):
            _plan_declarations({"contractVersion": 6, "blocks": [
                {"kind": "attachedDeclarations", "owner": first, "attachments": [{}]}]})

    def test_named_navier_proof_fallback_preserves_its_source_arguments(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanprint-fallback-source-") as temporary:
            path = Path(temporary) / "legacy.json"
            field = {"name": "mixed_error", "type": {
                "tex": "\\LeanCode{referenceCoefficients \\char8943{}}",
                "leanSource": "referenceCoefficients ⋯ referenceCoefficients ⋯"}}
            entry = {"name": "NavierStokes.NaturalProfile.ProfileFamily",
                     "sourceSpan": {"text": "d.coefficients.epsilon_pos " * 2},
                     "fields": [field]}
            path.write_text(json.dumps({"declarations": [entry]}), encoding="utf-8")
            self.assertEqual(_compare_named_fallback(path, "navier-stokes")["status"], "fail")
            field["type"]["leanSource"] = ("referenceCoefficients d.coefficients.epsilon_pos "
                                           "referenceCoefficients d.coefficients.epsilon_pos")
            field["type"]["fallbackSources"] = [field["type"]["leanSource"]]
            field["type"]["tex"] = "\\LeanCode{referenceCoefficients proof arguments}"
            path.write_text(json.dumps({"declarations": [entry]}), encoding="utf-8")
            self.assertEqual(_compare_named_fallback(path, "navier-stokes")["status"], "pass")

    def test_source_corrected_navier_reference_cone_is_exactly_scoped(self) -> None:
        for (declaration, field, property_name), (old, new) in REVIEWED_NAVIER_FIELDS.items():
            self.assertTrue(_reviewed_navier_field(declaration, field, property_name, old, new))
            self.assertFalse(_reviewed_navier_field(declaration, field, property_name,
                                                    old, new + "x"))
            self.assertFalse(_reviewed_navier_field(declaration, field + "Other",
                                                    property_name, old, new))

    def test_exact_review_requires_text_source_and_typed_expression(self) -> None:
        declaration = {"name": "Example.Record", "leanType": "Type",
                       "sourceSpan": {"file": "Example.lean", "text": "field : Fin 3 → ℝ"}}
        field = {"name": "field", "id": "Example.Record.field",
                 "type": {"kind": "arrow", "tex": r"\{0,\ldots,2\}\to\mathbb R",
                          "sourceConstant": "Fin"}}
        old, new = r"[3]\to\mathbb R", r"\{0,\ldots,2\}\to\mathbb R"
        row = {"fieldId": field["id"],
               "sourceSpanSha256": _canonical_digest(declaration["sourceSpan"]),
               "declarationLeanTypeSha256": _canonical_digest(declaration["leanType"]),
               "typedFieldSha256": _canonical_digest(field["type"]),
               "pairs": {"typeTex": {"oldSha256": digest(old.encode()),
                                     "newSha256": digest(new.encode())}}}
        ledger = {"fields": {(0, declaration["name"], 0, field["name"]): row}}
        reviewed = lambda d, f, text: _reviewed_field_pair(
            ledger, 0, d, 0, f, "typeTex", old, text)
        self.assertTrue(reviewed(declaration, field, new))
        self.assertFalse(reviewed(declaration, field, new.replace("2", "3")))
        changed = deepcopy(declaration)
        changed["sourceSpan"]["text"] = "field : Fin 4 → ℝ"
        self.assertFalse(reviewed(changed, field, new))
        changed = deepcopy(field)
        changed["type"]["sourceConstant"] = "Finset.Icc"
        self.assertFalse(reviewed(declaration, changed, new))
        changed = deepcopy(declaration)
        changed["leanType"] = "Prop"
        self.assertFalse(reviewed(changed, field, new))
        declaration["type"] = {"kind": "arrow", "tex": new,
                               "sourceConstant": "Fin"}
        root_row = {"sourceSpanSha256": _canonical_digest(declaration["sourceSpan"]),
                    "declarationLeanTypeSha256": _canonical_digest(declaration["leanType"]),
                    "typedRootSha256": _canonical_digest(declaration["type"]),
                    "oldSha256": digest(old.encode()), "newSha256": digest(new.encode())}
        root_ledger = {"roots": {(0, declaration["name"], "typeTex"): root_row}}
        self.assertTrue(_reviewed_root_pair(root_ledger, 0, declaration, "typeTex", old, new))
        changed = deepcopy(declaration)
        changed["type"]["sourceConstant"] = "Finset.Icc"
        self.assertFalse(_reviewed_root_pair(root_ledger, 0, changed, "typeTex", old, new))
        self.assertFalse(_reviewed_root_pair(root_ledger, 0, declaration, "typeTex", old,
                                              new.replace("2", "3")))

    def test_ckn_inherited_field_review_changes_only_the_named_view(self) -> None:
        owner = "CKNChallenge.LocalWeakNSESolution"
        self.assertTrue(_reviewed_ckn_inherited_field(
            owner, "energyRegularity", "typeTex",
            r"\mathsf{Energy}_{q}(\mathit{toNSEData};U\times J)",
            r"\mathsf{Energy}_{q}((u,D_xu,p,f);U\times J)"))
        self.assertTrue(_reviewed_ckn_inherited_field(
            owner, "toNSEData", "bindingTex",
            r"\mathit{toNSEData} : \mathsf{Data}(\Omega, I)",
            r"(u,D_xu,p,f) : \mathsf{Data}(\Omega,\allowbreak I)"))
        self.assertFalse(_reviewed_ckn_inherited_field(
            owner, "energyRegularity", "typeTex",
            r"\mathsf{Energy}_{q}(\mathit{toNSEData};U\times J)",
            r"\mathsf{Energy}_{q}((u,D_xu,p,f);U\times K)"))
        self.assertFalse(_reviewed_ckn_inherited_field(
            "CKNChallenge.Other", "toNSEData", "nameTex",
            r"\mathit{toNSEData}", "(u,D_xu,p,f)"))

    def test_independent_ckn_constructor_audit_is_required_for_fidelity(self) -> None:
        rows = [{"gate": name, "status": "pass", "detail": "fixture"}
                for name in ("legacy-visible-text", "frozen-definition-bodies",
                             "navier-mixed-error-fallback", "plan-contract",
                             "selection-coverage", "document-inventory", "declaration-order",
                             "source-semantics", "source-provenance", "renderer-trace")]
        rows += [{"gate": "generated-output", "status": "pass", "detail": "fixture"} for _ in range(4)]
        rows.append({"gate": "legacy-wire-diagnostic", "status": "pass", "detail": "fixture",
                     "logicalMismatchCount": 0,
                     "logicalOldHashMatches": sum(x.get("logicalPresentationSha256") is not None
                                                   for x in snapshot("ckn-expressions")["entries"])})
        self.assertEqual(_migration_fidelity(rows, "ckn-expressions")["status"], "blocked")
        rows.append({"gate": "ckn-inheritance", "status": "fail", "detail": "lost parent proof"})
        self.assertEqual(_migration_fidelity(rows, "ckn-expressions")["status"], "fail")

    def test_visual_review_cannot_certify_changed_artifacts_or_partial_pages(self) -> None:
        spec = importlib.util.spec_from_file_location("leanprint_validator_under_test",
                                                    ROOT / "scripts/validate.py")
        self.assertIsNotNone(spec)
        self.assertIsNotNone(spec.loader)
        validate = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(validate)

        with tempfile.TemporaryDirectory(prefix="leanprint-visual-review-") as temporary:
            root = Path(temporary)
            folder = root / "targets/mini"
            folder.mkdir(parents=True)
            pdf = folder / "document.pdf"
            html = folder / "document.html"
            screenshot = root / "review.png"
            pdf.write_bytes(b"%PDF-1.7\nsynthetic review boundary\n%%EOF")
            html.write_text("<html><body>first</body></html>", encoding="utf-8")
            screenshot.write_bytes(b"\x89PNG\r\n\x1a\nsynthetic screenshot")
            pdf_view = {"path": str(screenshot), "sha256": file_digest(screenshot),
                        "sourcePdfSha256": file_digest(pdf), "inspected": True,
                        "pageCount": 1, "rasterPages": [
                            {"page": 1, "path": str(screenshot), "sha256": file_digest(screenshot)}],
                        "inspectedPages": [1], "finding": "Page is readable"}
            html_view = {"path": str(screenshot), "sha256": file_digest(screenshot),
                         "sourceHtmlSha256": file_digest(html), "inspected": True,
                         "inspection": "Viewport is readable"}
            entry = {"status": "pass", "pdf": pdf_view,
                     "htmlNarrow": html_view.copy(), "htmlWide": html_view.copy()}
            review_path = root / "visual-review.json"
            def check() -> dict:
                review_path.write_text(json.dumps({"targets": {"mini": entry}}), encoding="utf-8")
                with patch.object(validate, "_pdf_page_count", return_value=1):
                    return validate.visual_review_gate(review_path, ("mini",), root / "targets")
            self.assertEqual(check()["status"], "pass")
            html.write_text("<html><body>changed</body></html>", encoding="utf-8")
            self.assertIn("stale document.html", check()["detail"])
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view["sourceHtmlSha256"] = file_digest(html)
            pdf.write_bytes(pdf.read_bytes() + b" changed")
            self.assertIn("stale document.pdf", check()["detail"])
            pdf_view["sourcePdfSha256"] = file_digest(pdf)
            screenshot.write_bytes(screenshot.read_bytes() + b" changed")
            self.assertIn("screenshot hash differs", check()["detail"])
            screenshot_hash = file_digest(screenshot)
            pdf_view["sha256"] = screenshot_hash
            pdf_view["rasterPages"][0]["sha256"] = screenshot_hash
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view["sha256"] = screenshot_hash
            pdf_view["inspectedPages"] = []
            self.assertIn("not every PDF page was inspected", check()["detail"])
            pdf_view["inspectedPages"] = [1]
            entry["htmlNarrow"]["bottomScreenshot"] = str(screenshot)
            entry["htmlNarrow"]["bottomScreenshotSha256"] = "0" * 64
            self.assertIn("bottom screenshot hash differs", check()["detail"])
            entry["htmlNarrow"].pop("bottomScreenshot")
            entry["htmlNarrow"].pop("bottomScreenshotSha256")
            entry["htmlNarrow"]["iotaScreenshots"] = [
                {"declarationId": "probe.iota", "path": str(screenshot), "sha256": "0" * 64}]
            self.assertIn("iota screenshot hash differs", check()["detail"])
            entry["htmlNarrow"].pop("iotaScreenshots")
            folder.rename(root / "targets/navier-stokes")
            def check_navier() -> dict:
                review_path.write_text(json.dumps({"targets": {"navier-stokes": entry}}),
                                       encoding="utf-8")
                with patch.object(validate, "_pdf_page_count", return_value=1):
                    return validate.visual_review_gate(
                        review_path, ("navier-stokes",), root / "targets")
            self.assertIn("lacks the two reviewed ι fallbacks", check_navier()["detail"])
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view["iotaScreenshots"] = [
                    {"declarationId": name, "path": str(screenshot), "sha256": screenshot_hash}
                    for name in ("probe.iota-left", "probe.iota-right")]
            self.assertEqual(check_navier()["status"], "pass")
            (root / "targets/navier-stokes").rename(root / "targets/coarse-de-giorgi")
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view.pop("iotaScreenshots")
            def check_coarse() -> dict:
                review_path.write_text(json.dumps({"targets": {"coarse-de-giorgi": entry}}),
                                       encoding="utf-8")
                with patch.object(validate, "_pdf_page_count", return_value=1):
                    return validate.visual_review_gate(
                        review_path, ("coarse-de-giorgi",), root / "targets")
            self.assertIn("lacks the two reviewed set-builder regions",
                          check_coarse()["detail"])
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view["setBuilderScreenshots"] = [
                    {"declarationId": name, "path": str(screenshot), "sha256": screenshot_hash}
                    for name in ("probe.weighted-solutions", "probe.weighted-subsolutions")]
            self.assertEqual(check_coarse()["status"], "pass")
            entry["htmlWide"]["setBuilderScreenshots"][1]["sha256"] = "0" * 64
            self.assertIn("set-builder screenshot hash differs", check_coarse()["detail"])

    def test_reproducibility_oracle_rejects_partial_or_changed_runs(self) -> None:
        spec = importlib.util.spec_from_file_location("leanprint_repro_under_test",
                                                    ROOT / "scripts/compare_runs.py")
        self.assertIsNotNone(spec)
        self.assertIsNotNone(spec.loader)
        oracle = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(oracle)
        targets = {}
        for name, source in oracle.REQUIRED_TARGETS.items():
            targets[name] = {
                "mode": "fresh-source", "status": "pass",
                "source": source.relative_to(ROOT).as_posix(),
                "sourceSha256": file_digest(source),
                "commands": [["lean", "run", name]],
                "sourceModuleFingerprints": {"LeanPrint.Compile": "a" * 64},
                "sourceMigrations": [],
                "coverage": {"version": 1}, "diagnostics": {"version": 1},
                "artifacts": {artifact: {"bytes": 32,
                                        "sha256": digest(f"{name}/{artifact}".encode())}
                              for artifact in oracle.ARTIFACTS},
            }
        first = {"mode": "fresh-source", "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
                 "corpusManifestSha256": file_digest(MANIFEST), "targets": targets}
        self.assertEqual(oracle.compare(first, deepcopy(first))["status"], "pass")
        self.assertEqual(oracle.compare([], first)["status"], "fail")
        second = deepcopy(first)
        del second["targets"]["navier-stokes"]
        self.assertEqual(oracle.compare(first, second)["status"], "fail")
        second = deepcopy(first)
        second["targets"]["navier-stokes"]["sourceModuleFingerprints"]["LeanPrint.Compile"] = "b" * 64
        self.assertEqual(oracle.compare(first, second)["status"], "fail")
        second = deepcopy(first)
        second["targets"]["navier-stokes"]["artifacts"]["document.pdf"]["bytes"] = 0
        self.assertEqual(oracle.compare(first, second)["status"], "fail")
        second = deepcopy(first)
        second["targets"]["navier-stokes"]["sourceMigrations"] = [{"generatorSha256": "c" * 64}]
        self.assertEqual(oracle.compare(first, second)["status"], "fail")
        second = deepcopy(first)
        second["corpusManifestSha256"] = "0" * 64
        self.assertEqual(oracle.compare(first, second)["status"], "fail")

    def test_a20_requires_the_current_artifact_bytes(self) -> None:
        validator_spec = importlib.util.spec_from_file_location(
            "leanprint_validator_a20_under_test", ROOT / "scripts/validate.py")
        oracle_spec = importlib.util.spec_from_file_location(
            "leanprint_repro_a20_under_test", ROOT / "scripts/compare_runs.py")
        self.assertIsNotNone(validator_spec)
        self.assertIsNotNone(validator_spec.loader)
        self.assertIsNotNone(oracle_spec)
        self.assertIsNotNone(oracle_spec.loader)
        validate = importlib.util.module_from_spec(validator_spec)
        oracle = importlib.util.module_from_spec(oracle_spec)
        validator_spec.loader.exec_module(validate)
        oracle_spec.loader.exec_module(oracle)

        with tempfile.TemporaryDirectory(prefix="leanprint-a20-oracle-") as temporary:
            root = Path(temporary)
            output_root = root / "targets"
            targets = {}
            for name, source in oracle.REQUIRED_TARGETS.items():
                artifacts = {}
                for artifact in oracle.ARTIFACTS:
                    path = output_root / name / artifact
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(f"{name}/{artifact}\n".encode())
                    artifacts[artifact] = {"bytes": path.stat().st_size,
                                           "sha256": file_digest(path)}
                targets[name] = {
                    "mode": "fresh-source", "status": "pass",
                    "source": source.relative_to(ROOT).as_posix(),
                    "sourceSha256": file_digest(source),
                    "commands": [["lean", "run", name]],
                    "sourceModuleFingerprints": {"LeanPrint.Compile": "a" * 64},
                    "sourceMigrations": [], "coverage": {"version": 1},
                    "diagnostics": {"version": 1}, "artifacts": artifacts,
                }
            run = {
                "mode": "fresh-source",
                "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
                "corpusManifestSha256": file_digest(MANIFEST), "targets": targets,
            }
            first_path, second_path = root / "first.json", root / "second.json"
            for path in (first_path, second_path):
                path.write_text(json.dumps(run), encoding="utf-8")
            result = oracle.compare(run, deepcopy(run))
            self.assertEqual(result["status"], "pass")
            result["runs"] = [str(first_path), str(second_path)]
            report_path = root / "reproducibility.json"
            report_path.write_text(json.dumps(result), encoding="utf-8")
            def check() -> dict:
                return validate.reproducibility_gate(
                    output_root, report_path, (first_path, second_path))
            self.assertEqual(check()["status"], "pass")
            changed = output_root / "navier-stokes/document.pdf"
            changed.write_bytes(changed.read_bytes() + b"changed")
            self.assertIn("Current navier-stokes/document.pdf differs", check()["detail"])
            changed.write_bytes(b"navier-stokes/document.pdf\n")
            result["targets"]["navier-stokes"]["status"] = "fail"
            report_path.write_text(json.dumps(result), encoding="utf-8")
            self.assertIn("Comparator result is stale", check()["detail"])

    def test_comma_break_review_preserves_the_entire_math_stream(self) -> None:
        self.assertTrue(_comma_break_only(r"F(x, y)=G(x, y)",
                                          r"F(x,\allowbreak y)=G(x,\allowbreak y)"))
        self.assertFalse(_comma_break_only(r"F(x, y)", r"F(x,\allowbreak z)"))
        self.assertFalse(_comma_break_only(r"F(x, y)", r"F(x, y)\allowbreak"))
        self.assertFalse(_comma_break_only(r"F(x, y)", r"F(x,\allowbreak y)+1"))

    def test_product_break_review_preserves_operators_and_operands(self) -> None:
        old = r"a \cdot b + c \cdot d, e"
        self.assertTrue(_physical_break_only(
            old, r"a \cdot\allowbreak\; b + c \cdot\allowbreak\; d,\allowbreak e"))
        self.assertFalse(_physical_break_only(old,
                         r"a \cdot\allowbreak\; z + c \cdot d, e"))
        self.assertFalse(_physical_break_only(old,
                         r"a +\allowbreak\; b + c \cdot d, e"))
        self.assertFalse(_physical_break_only(old,
                         r"a \cdot\allowbreak b + c \cdot d, e"))
        self.assertFalse(_physical_break_only(old,
                         r"a \cdot \allowbreak\; b + c \cdot d, e"))
        self.assertFalse(_physical_break_only(old,
                         r"a \cdot\allowbreak\; b - c \cdot d, e"))
        self.assertFalse(_physical_break_only(r"\cdots + x",
                         r"\cdot\allowbreak\;s + x"))
        self.assertIsNone(_strip_product_hints(r"\cdot\allowbreak\;s + x"))
        self.assertEqual(_strip_product_hints(r"a\cdot\allowbreak\; b"),
                         r"a\cdot b")

    def test_coarse_delimiter_layout_preserves_glyphs_and_grouping(self) -> None:
        target = "coarse-de-giorgi"
        declaration = "AnalysisDefsTargets.CoarseDeGiorgi.IsWeightedSobolevApproximation"
        field = "locallyL1Convergent"
        old = r"\left(x+y\right)"
        def reviewed(new: str) -> bool:
            return _reviewed_coarse_field(target, declaration, field,
                                          "typeTex", old, new)
        self.assertTrue(reviewed(r"\Bigl(x+y\Bigr)"))
        self.assertFalse(reviewed(r"\Bigl(x-y\Bigr)"))
        self.assertFalse(reviewed(r"\Bigl[x+y\Bigr]"))
        self.assertFalse(reviewed(r"\Bigl(y+x\Bigr)"))

    def test_paired_parenthesis_layout_rejects_math_or_pair_changes(self) -> None:
        old = r"\left(a \cdot b, c + \left(d\right)\right)"
        self.assertTrue(_paired_parenthesis_layout_only(
            old, r"\Bigl(a \cdot\allowbreak\; b,\allowbreak c + "
                 r"\Bigl(d\Bigr)\Bigr)"))
        self.assertFalse(_paired_parenthesis_layout_only(
            old, r"\Bigl(a \cdot b, c + \Bigl(d\right)\Bigr)"))
        self.assertFalse(_paired_parenthesis_layout_only(
            old, r"\Bigl[a \cdot b, c + \Bigl(d\Bigr)\Bigr]"))
        self.assertFalse(_paired_parenthesis_layout_only(
            old, r"\Bigl(a + b, c + \Bigl(d\Bigr)\Bigr)"))
        self.assertFalse(_paired_parenthesis_layout_only(
            old, r"\Bigl(a \cdot b, c + \Bigl(d\Bigr)"))

    def test_coarse_normed_phrase_preserves_the_typed_class(self) -> None:
        old = (r"(F\text{ is a normed }\mathbb R\text{-vector space}"
               r" \to P(F))")
        expected = (r"((F\text{ is a normed vector space over }\mathbb R)"
                    r" \to P(F))")
        def reviewed(new: str) -> bool:
            return _reviewed_coarse_normed_phrase(
                "coarse-de-giorgi", "AnalysisDefs.Analysis.scalarTestNegativeSobolevSize",
                old, new)
        self.assertTrue(reviewed(expected))
        self.assertFalse(reviewed(expected.replace(r"\mathbb R", r"\mathbb C")))
        self.assertFalse(reviewed(expected.replace("P(F)", "Q(F)")))
        self.assertFalse(reviewed(expected.replace("space over }", "space on }")))

    def test_kdv_authored_parent_alias_is_exact_and_plan_gated(self) -> None:
        declaration = "AnalysisDefsTargets.KdV.H1Solution"
        old = r"\mathit{regularity} : (u,D_xu)\text{ has }H^1\text{ regularity}"
        new = r"\mathit{regularity} : \mathit{data}\text{ has }H^1\text{ regularity}"
        reviewed = lambda value, plan=True: _reviewed_kdv_parent_alias(
            declaration, "regularity", "bindingTex", old, value, plan)
        self.assertTrue(reviewed(new))
        self.assertFalse(reviewed(new, False))
        self.assertFalse(reviewed(new.replace("H^1", "H^2")))
        self.assertFalse(_reviewed_kdv_parent_alias(
            declaration, "toKdVData", "typeTex", old, new, True))
        receiver = {"tex": r"\mathit{data}", "references": ["parent-id"],
                    "fragments": [{"kind": "reference", "target": {"bindingId": "parent-id"},
                                   "children": [{"kind": "text", "tex": r"\mathit{data}"}]}]}
        plan = {"contractVersion": 6, "blocks": [{"kind": "declaration", "value": {
            "name": declaration,
            "parents": [{"name": "AnalysisDefsTargets.KdV.KdVData", "fields": [],
                         "components": {"tex": "(u,D_xu)"}, "receiver": receiver}],
            "logicalEvidence": {"parents": [{"fields": [
                {"name": name} for name in ("u", "Dxu", "weakDerivative")]}],
                "fields": [{"name": "toKdVData", "parent": True, "binderId": "parent-id"}]},
            "fields": [{"name": "regularity", "body": {"kind": "formula", "expr": {
                "tex": r"\mathit{data}\text{ has }H^1\text{ regularity}"}}}]}}]}
        self.assertEqual(_compare_parent_alias(plan, "kdv-targets")["status"], "pass")
        for key in ("receiver", "references", "fragments"):
            changed = deepcopy(plan)
            parent = changed["blocks"][0]["value"]["parents"][0]
            (parent if key == "receiver" else parent["receiver"]).pop(key)
            self.assertEqual(_compare_parent_alias(changed, "kdv-targets")["status"], "fail")
        changed = deepcopy(plan)
        changed["blocks"][0]["value"]["parents"][0]["receiver"]["references"] = ["other-parent"]
        self.assertEqual(_compare_parent_alias(changed, "kdv-targets")["status"], "fail")

    def test_coarse_combined_typed_marker_and_layout_is_exact(self) -> None:
        target = "coarse-de-giorgi-mathlib"
        declaration = "AnalysisDefsTargets.CoarseDeGiorgiMathlib.localBoundednessLpLq"
        old = snapshot(target)["entries"][38]["typeTex"]
        expected = old.replace("d - 1", r"{d}_{(\mathbb R)} - 1").replace(
            r"\left(", r"\Bigl(").replace(r"\right)", r"\Bigr)").replace(
                r"\cdot ", r"\cdot\allowbreak\; ")
        reviewed = lambda value: _reviewed_coarse_root(target, declaration, old, value)
        self.assertTrue(reviewed(expected))
        self.assertFalse(reviewed(expected.replace(r"\frac{2}", r"\frac{3}")))
        self.assertFalse(reviewed(expected.replace(r"\Bigl(", r"\Bigl[", 1)))
        self.assertFalse(reviewed(expected.replace(r"{d}_{(\mathbb R)}",
                                                   r"{d}_{(\mathbb C)}", 1)))
        polynomial = "AnalysisDefsTargets.CoarseDeGiorgiMathlib.PolynomialSharpnessFamily"
        old_field = snapshot(target)["entries"][52]["fields"][8]["typeTex"]
        expected_field = old_field.replace("d - 1", r"{d}_{(\mathbb R)} - 1").replace(
            r"\left(", r"\Bigl(").replace(r"\right)", r"\Bigr)").replace(
                r"\cdot ", r"\cdot\allowbreak\; ")
        field_reviewed = lambda value: _reviewed_coarse_field(
            target, polynomial, "subcriticalPowerDivergence", "typeTex",
            old_field, value)
        self.assertTrue(field_reviewed(expected_field))
        self.assertFalse(field_reviewed(expected_field.replace(r"\nu <", r"\nu >")))
        self.assertFalse(field_reviewed(expected_field.replace(r"\Bigr)", r"\Bigr]", 1)))

    def test_navier_named_source_corrections_compose_only_with_physical_hints(self) -> None:
        cone = "NavierStokes.PrimaryRepresentatives.ReferenceCone"
        old = r"0 < 2 \cdot F \cdot g_{x} + \lVert g\rVert^{2}"
        new = (r"0 < 2 \cdot\allowbreak\; F \cdot\allowbreak\; g_{0}"
               r" + \lVert g\rVert^{2}")
        reviewed = lambda value: _reviewed_navier_field(
            cone, "opening_pos", "typeTex", old, value)
        self.assertTrue(reviewed(new))
        self.assertFalse(reviewed(new.replace("g_{0}", "g_{x}")))
        self.assertFalse(reviewed(new.replace(r"\cdot", "+", 1)))
        self.assertFalse(reviewed(new.replace(r"\lVert g\rVert^{2}",
                                              r"\lVert g\rVert^{3}")))
        old_width = r"2 \cdot \delta < \log\left(\frac{41}{40}\right)"
        new_width = (r"2 \cdot\allowbreak\; \delta < "
                     r"\log\left({\frac{41}{40}}_{(\mathbb R)}\right)")
        declaration = {
            "name": "NavierStokes.ReferenceUniformStocks.Choice",
            "sourceSpan": {"text": "δ_lt : 2*δ < rampLimit"},
        }
        field = {"name": "δ_lt"}
        width_reviewed = lambda value: _reviewed_navier_typed_field(
            declaration, field, old_width, value)
        self.assertTrue(width_reviewed(new_width))
        self.assertFalse(width_reviewed(new_width.replace("41", "42")))
        self.assertFalse(width_reviewed(new_width.replace(r"\mathbb R", r"\mathbb C")))

    def test_navier_corrected_lambda_requires_visible_body_and_source_links(self) -> None:
        source = ("noncomputable def corrected (a : WaveCoefficients D) (s : StripData D)\n"
                  "    (d : GraphDirections D) (ψ : ℕ → D → ℝ) : WaveCoefficients D :=\n"
                  "  (a.withCutoff ψ).addAmplitude ((a.withCutoff ψ).curlCorrection s d)")
        tex = (r"\mathit{amplitude}:=(n : \mathbb{N}, x : D) \mapsto "
               r"\mathit{amplitude}(a_{\psi}(a,\allowbreak \psi))(n,\allowbreak x) + "
               r"r_{\mathrm{curl}}(a_{\psi}(a,\allowbreak \psi),\allowbreak s,"
               r"\allowbreak d,\allowbreak n,\allowbreak x)")
        reference = lambda suffix: {"kind": "reference", "target": {
            "declaration": "NavierStokes.LinearWaveBounds.WaveCoefficients." + suffix},
            "children": []}
        rhs = {"tex": tex, "leanFallback": None, "fragments": [
            reference("withCutoff"), reference("amplitude"), reference("curlCorrection")]}
        declaration = {"name": "NavierStokes.LinearWaveBounds.WaveCoefficients.corrected",
                       "source": {"text": source},
                       "displayBody": {"expr": {"equation": {"rhs": rhs}}}}
        plan = {"contractVersion": 2,
                "blocks": [{"kind": "declaration", "value": declaration}]}
        self.assertEqual(_compare_navier_corrected_lambda(plan)["status"], "pass")
        split = deepcopy(plan)
        split_rhs = split["blocks"][0]["value"]["displayBody"]["expr"]["equation"]["rhs"]
        split_rhs["tex"] = tex.replace(r"\mathit{amplitude}:=(n",
                                       r"\mathit{amplitude}:=\\&\quad (n")
        self.assertEqual(_compare_navier_corrected_lambda(split)["status"], "pass")
        split_rhs["tex"] = split_rhs["tex"].replace(r"\mapsto", r"\to")
        self.assertEqual(_compare_navier_corrected_lambda(split)["status"], "fail")
        changed = deepcopy(plan)
        changed_rhs = changed["blocks"][0]["value"]["displayBody"]["expr"]["equation"]["rhs"]
        changed_rhs["tex"] = changed_rhs["tex"].replace(r"\mapsto", "")
        self.assertEqual(_compare_navier_corrected_lambda(changed)["status"], "fail")
        changed_rhs["tex"] = tex.replace(" + r_", " - r_")
        self.assertEqual(_compare_navier_corrected_lambda(changed)["status"], "fail")
        changed_rhs["tex"] = tex
        changed_rhs["fragments"].pop()
        self.assertEqual(_compare_navier_corrected_lambda(changed)["status"], "fail")

    def test_scope_translation_includes_prop_definitions_and_proof_fields(self) -> None:
        old_scope = {"kind": "scope", "label": "For every",
                     "bindings": [{"id": "x", "bindingTex": "x : X"}],
                     "body": {"kind": "formula", "expr": {"tex": "P(x)"}}}
        shown_scope = {"kind": "scope", "label": "For every",
                       "bindings": [{"id": "x", "tex": "x : X"}],
                       "body": {"kind": "formula", "expr": {"tex": "P(x)"}}}
        legacy = {"declarations": [
            {"name": "statement", "kind": "definition",
             "definition": {"isProp": True, "body": {"logical": old_scope}}},
            {"name": "record", "kind": "structure", "fields": [
                {"name": "condition", "isProp": True, "type": {"logical": old_scope}},
                {"name": "function", "isProp": False, "type": {"logical": old_scope}}]}]}
        plan = {"contractVersion": 3, "blocks": [
            {"kind": "declaration", "value": {
                "name": "statement", "displayBody": shown_scope}},
            {"kind": "declaration", "value": {"name": "record", "fields": [
                {"name": "condition", "body": shown_scope},
                {"name": "function", "body": {"kind": "formula", "expr": {"tex": "f : X → X"}}}]}}]}
        row, checked = _compare_scope_translation(legacy, plan, "fixture")
        self.assertEqual((row["status"], checked), ("pass", 2))
        for declaration, field in ((0, False), (1, True)):
            changed = deepcopy(plan)
            target = changed["blocks"][declaration]["value"]
            target = target["fields"][0] if field else target
            target["body" if field else "displayBody"] = {"kind": "formula", "expr": {"tex": "P(x)"}}
            self.assertEqual(_compare_scope_translation(legacy, changed, "fixture")[0]["status"], "fail")
        renamed = deepcopy(plan)
        renamed["blocks"][1]["value"]["fields"][0]["name"] = "other"
        self.assertEqual(_compare_scope_translation(legacy, renamed, "fixture")[0]["status"], "fail")

    def test_nested_scope_gate_rejects_lost_assumptions_math_and_binder_order(self) -> None:
        def formula(tex: str, reference: str) -> dict:
            return {"kind": "formula", "expr": {"tex": tex, "references": [reference]}}

        old = {"kind": "scope", "label": "For every",
               "bindings": [{"id": "x", "bindingTex": "x\\in X"}],
               "body": {"kind": "scope", "label": "If",
                        "bindings": [{"id": "h1", "type": {"tex": "P(x)", "references": ["x"]}},
                                     {"id": "h2", "type": {"tex": "Q(x)", "references": ["x"]}}],
                        "premises": [formula("P(x)", "x"), formula("Q(x)", "x")],
                        "body": {"kind": "scope", "label": "For every",
                                 "bindings": [{"id": "y", "bindingTex": "y\\in Y"}],
                                 "body": {"kind": "group", "children": []}}}}
        new = {"kind": "scope", "label": "For every",
               "bindings": [{"id": "x", "tex": "x\\in X"}],
               "body": {"kind": "assumption", "label": "If",
                        "bindings": [{"id": "h1", "tex": "P(x)",
                                      "formula": {"tex": "P(x)", "references": ["x"]}},
                                     {"id": "h2", "tex": "Q(x)",
                                      "formula": {"tex": "Q(x)", "references": ["x"]}}],
                        "premises": [formula("P(x)", "x"), formula("Q(x)", "x")],
                        "body": {"kind": "scope", "label": "For every",
                                 "bindings": [{"id": "y", "tex": "y\\in Y"}],
                                 "body": {"kind": "group", "children": []}}}}
        self.assertEqual(_scope_semantic_errors(old, new), [])
        missing = deepcopy(new)
        missing["body"] = missing["body"]["body"]
        self.assertTrue(_scope_semantic_errors(old, missing))
        missing_tex = deepcopy(new)
        del missing_tex["bindings"][0]["tex"]
        self.assertTrue(_scope_semantic_errors(old, missing_tex))
        sourced_old, sourced_new = deepcopy(old), deepcopy(new)
        sourced_old["bindings"][0]["sources"] = [{"id": "x"}, {"id": "z"}]
        sourced_new["bindings"][0]["originalBinding"] = {
            "sources": [{"id": "x"}, {"id": "z"}]}
        self.assertEqual(_scope_semantic_errors(sourced_old, sourced_new), [])
        sourced_new["bindings"][0]["originalBinding"]["sources"].reverse()
        self.assertTrue(_scope_semantic_errors(sourced_old, sourced_new))
        changed_math = deepcopy(new)
        changed_math["body"]["premises"][1]["expr"]["tex"] = "not Q(x)"
        self.assertTrue(_scope_semantic_errors(old, changed_math))
        changed_reference = deepcopy(new)
        changed_reference["body"]["premises"][1]["expr"]["references"] = ["y"]
        self.assertTrue(_scope_semantic_errors(old, changed_reference))
        changed_binding_reference = deepcopy(new)
        changed_binding_reference["body"]["bindings"][0]["formula"] = {
            "tex": "P(x)", "references": ["y"]}
        self.assertTrue(_scope_semantic_errors(old, changed_binding_reference))
        added_premise = deepcopy(new)
        added_premise["premises"] = [formula("R(x)", "x")]
        self.assertTrue(_scope_semantic_errors(old, added_premise))
        carried = deepcopy(new)
        carried_if = carried["body"]
        carried_if["kind"] = "scope"
        carried_if["premises"] = []
        for binding, premise in zip(carried_if["bindings"], old["body"]["premises"]):
            binding["formula"] = deepcopy(premise["expr"])
        self.assertEqual(_scope_semantic_errors(old, carried), [])
        carried_if["bindings"][0]["formula"]["tex"] = "not P(x)"
        self.assertTrue(_scope_semantic_errors(old, carried))
        carried_if["bindings"][0]["formula"]["tex"] = "P(x)"
        carried_if["bindings"][0]["formula"]["references"] = ["y"]
        self.assertTrue(_scope_semantic_errors(old, carried))
        grouped_old = deepcopy(old)
        grouped_if = grouped_old["body"]
        grouped_if["bindings"] = [{"id": "h", "type": {
            "tex": r"P(x) \lor Q(x)", "references": ["x"]}}]
        grouped_if["premises"] = [{"kind": "group", "role": "alternatives",
                                   "children": [formula("P(x)", "x"),
                                                formula("Q(x)", "x")]}]
        grouped_new = deepcopy(new)
        inline_if = grouped_new["body"]
        inline_if["kind"] = "scope"
        inline_if["bindings"] = [{"id": "h", "tex": r"P(x) \lor Q(x)",
                                  "formula": {"tex": r"P(x) \lor Q(x)",
                                              "references": ["x"]}}]
        inline_if["premises"] = []
        self.assertEqual(_scope_semantic_errors(grouped_old, grouped_new), [])
        inline_if["bindings"][0]["formula"]["tex"] = "P(x)"
        self.assertTrue(_scope_semantic_errors(grouped_old, grouped_new))
        inline_if["bindings"][0]["formula"]["tex"] = r"P(x) \land Q(x)"
        self.assertTrue(_scope_semantic_errors(grouped_old, grouped_new))
        # The same collapse must work recursively inside an explicit
        # assumption, while retaining every sibling premise and binder.
        nested_old, nested_new = deepcopy(old), deepcopy(new)
        nested_old_if = deepcopy(grouped_if)
        nested_new_if = deepcopy(inline_if)
        nested_new_if["bindings"][0]["formula"]["tex"] = r"P(x) \lor Q(x)"
        nested_old_if["bindings"].append({"id": "k", "type": {
            "tex": "R(x)", "references": ["x"]}})
        nested_old_if["premises"].append(formula("R(x)", "x"))
        nested_new_if["bindings"].append({"id": "k", "tex": "R(x)",
                                           "formula": {"tex": "R(x)",
                                                       "references": ["x"]}})
        nested_old_if["body"]["body"]["children"] = [formula("S(y)", "y")]
        nested_new_if["body"]["body"]["children"] = [formula("S(y)", "y")]
        nested_old["body"]["premises"][0] = nested_old_if
        nested_new["body"]["premises"][0] = nested_new_if
        self.assertEqual(_scope_semantic_errors(nested_old, nested_new), [])
        dropped_operand = deepcopy(nested_new)
        dropped_operand["body"]["premises"][0]["bindings"][0]["formula"]["tex"] = "P(x)"
        self.assertTrue(_scope_semantic_errors(nested_old, dropped_operand))
        dropped_ref = deepcopy(nested_new)
        dropped_ref["body"]["premises"][0]["bindings"][0]["formula"]["references"] = []
        self.assertTrue(_scope_semantic_errors(nested_old, dropped_ref))
        dropped_binder = deepcopy(nested_new)
        dropped_binder["body"]["premises"][0]["bindings"].pop()
        self.assertTrue(_scope_semantic_errors(nested_old, dropped_binder))
        reordered_binders = deepcopy(nested_new)
        reordered_binders["body"]["premises"][0]["bindings"].reverse()
        self.assertTrue(_scope_semantic_errors(nested_old, reordered_binders))
        changed_child = deepcopy(nested_new)
        changed_child["body"]["premises"][0]["body"]["body"]["children"][0]["expr"]["tex"] = "T(y)"
        self.assertTrue(_scope_semantic_errors(nested_old, changed_child))
        plain_old, plain_new = deepcopy(nested_old), deepcopy(nested_new)
        plain_old["body"]["premises"][0]["premises"] = []
        plain_new["body"]["premises"][0]["premises"] = []
        self.assertEqual(_scope_semantic_errors(plain_old, plain_new), [])
        plain_new["body"]["premises"][0]["bindings"][0]["formula"]["references"] = ["y"]
        self.assertTrue(_scope_semantic_errors(plain_old, plain_new))
        reordered = deepcopy(new)
        reordered["body"]["body"]["bindings"][0] = {"id": "x", "tex": "x\\in X"}
        self.assertTrue(_scope_semantic_errors(old, reordered))

    def test_navier_sequence_premise_heading_normalization_preserves_children(self) -> None:
        old = {"kind": "group", "role": "sequence", "label": "The following hold",
               "children": [{"kind": "formula", "expr": {"tex": "P(x)",
                                                        "references": ["x"]}},
                            {"kind": "formula", "expr": {"tex": "Q(x)",
                                                        "references": ["x"]}}]}
        new = deepcopy(old)
        new["label"] = ""
        self.assertTrue(_premise_equivalent(old, new))
        changed = deepcopy(new)
        changed["children"][1]["expr"]["tex"] = "R(x)"
        self.assertFalse(_premise_equivalent(old, changed))
        changed = deepcopy(new)
        changed["children"][1]["expr"]["references"] = []
        self.assertFalse(_premise_equivalent(old, changed))
        changed = deepcopy(new)
        changed["children"].pop()
        self.assertFalse(_premise_equivalent(old, changed))
        changed = deepcopy(new)
        changed["role"] = "alternatives"
        self.assertFalse(_premise_equivalent(old, changed))
        changed = deepcopy(new)
        changed["label"] = "A different assertion"
        self.assertFalse(_premise_equivalent(old, changed))


def issue(gate: str, status: str, detail: str, target: str | None = None) -> dict:
    result = {"gate": gate, "status": status, "detail": detail}
    if target is not None:
        result["target"] = target
    return result


def _all_spans(node: Any, path: str = "$") -> list[tuple[str, dict]]:
    found: list[tuple[str, dict]] = []
    pending = [(path, node)]
    while pending:
        location, value = pending.pop()
        if isinstance(value, dict):
            if {"file", "startByte", "endByte", "text"} <= value.keys():
                found.append((location, value))
            pending.extend((f"{location}.{key}", child)
                           for key, child in reversed(list(value.items())))
        elif isinstance(value, list):
            pending.extend((f"{location}[{index}]", child)
                           for index, child in reversed(list(enumerate(value))))
    return found


def _verified_migration(source: Path) -> dict | None:
    """Check a generated source against the pinned adapter and its sidecar."""
    overlay_root = (ROOT / ".local/migration-source").resolve()
    if not source.is_relative_to(overlay_root):
        return None
    script = ROOT / "scripts/migration_sources.py"
    spec = importlib.util.spec_from_file_location("_leanprint_migration_sources", script)
    if spec is None or spec.loader is None:
        raise ValueError("Migration source verifier cannot be loaded")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    verify = getattr(module, "verify_provenance", None)
    if verify is None:
        raise ValueError("Migration source verifier is unavailable")
    metadata = verify(source)
    if not isinstance(metadata, dict):
        raise ValueError("Migration source has no verified provenance sidecar")
    return metadata


def _migration_span_matches(start: int, end: int, text: str, generated: bytes,
                            original: bytes, metadata: dict) -> bool:
    """Independently check every unchanged/edited byte in a generated span."""
    if generated[start:end].decode("utf-8") != text:
        return False
    segments: list[tuple[int, int, bytes]] = []
    for row in metadata["unchangedRanges"]:
        gs, ge = row["generatedStartByte"], row["generatedEndByte"]
        if ge - gs != row["originalEndByte"] - row["originalStartByte"]:
            return False
        left, right = max(start, gs), min(end, ge)
        if left < right:
            os = row["originalStartByte"] + left - gs
            if os < row["originalStartByte"] or os + right - left > row["originalEndByte"]:
                return False
            segments.append((left, right, original[os:os + right - left]))
    for row in metadata["edits"]:
        gs, ge = row["generatedStartByte"], row["generatedEndByte"]
        left, right = max(start, gs), min(end, ge)
        if left < right:
            if not isinstance(row.get("kind"), str) or not row["kind"]:
                return False
            replacement = row["replacement"].encode("utf-8")
            segments.append((left, right, replacement[left - gs:right - gs]))
    cursor = start
    for left, right, source_slice in sorted(segments):
        if left != cursor or generated[left:right] != source_slice:
            return False
        cursor = right
    return cursor == end


def _source_integrity(plan: dict, target: str) -> dict:
    spans = _all_spans(plan)
    if not spans:
        return issue("source-provenance", "fail", "No exact source spans in exported plan", target)
    sources = source_map()
    pinned_hashes = {(ROOT / row["corpusPath"]).resolve(): row["sha256"]
                     for row in read_json(MANIFEST)["sourceFiles"]}
    pinned_copies = set(pinned_hashes)
    source_bytes: dict[Path, bytes] = {}
    migrations: dict[Path, dict] = {}
    unresolved: list[str] = []
    invalid: list[str] = []
    migrated_spans = 0
    edited_spans = 0
    for location, span in spans:
        file_name = span["file"]
        if file_name in sources:
            source = sources[file_name].resolve()
        else:
            named = Path(file_name)
            source = (named if named.is_absolute() else ROOT / named).resolve()
        migrated = source not in pinned_copies
        if migrated and source not in migrations:
            try:
                metadata = _verified_migration(source)
                if metadata is None:
                    raise ValueError("source is neither pinned nor a verified migration")
                original = (ROOT / metadata["original"]).resolve()
                if original not in pinned_copies:
                    raise ValueError("migration original is not a pinned source fixture")
                if (ROOT / metadata["generated"]).resolve() != source:
                    raise ValueError("migration sidecar names another generated source")
                if metadata["originalSha256"] != pinned_hashes[original]:
                    raise ValueError("migration original hash differs from pinned manifest")
                if digest(original.read_bytes()) != pinned_hashes[original]:
                    raise ValueError("migration original bytes differ from pinned manifest")
                if metadata["generatorSha256"] != digest(
                        (ROOT / "scripts/migration_sources.py").read_bytes()):
                    raise ValueError("migration generator hash differs from current script")
                if metadata["generatedSha256"] != digest(source.read_bytes()):
                    raise ValueError("migration generated bytes differ from sidecar")
                migrations[source] = metadata
            except (ValueError, KeyError, TypeError, OSError) as exc:
                invalid.append(f"{location}: unverified source {file_name}: {exc}")
                continue
        if migrated and source not in migrations:
            continue
        if not source.is_file():
            unresolved.append(f"{location}: {span['file']}")
            continue
        if source not in source_bytes:
            source_bytes[source] = source.read_bytes()
        data = source_bytes[source]
        start, end = span["startByte"], span["endByte"]
        if (type(start) is not int or type(end) is not int or start < 0 or
                end < start or end > len(data)):
            invalid.append(f"{location}: invalid byte range")
            continue
        try:
            actual = data[start:end].decode("utf-8")
        except UnicodeDecodeError:
            invalid.append(f"{location}: range splits a UTF-8 character")
            continue
        if actual != span["text"]:
            invalid.append(f"{location}: source text differs at byte range {start}:{end}")
        elif migrated:
            metadata = migrations[source]
            original = (ROOT / metadata["original"]).resolve()
            if original not in source_bytes:
                source_bytes[original] = original.read_bytes()
            try:
                mapped = _migration_span_matches(start, end, span["text"], data,
                                                 source_bytes[original], metadata)
            except (KeyError, TypeError, ValueError, UnicodeDecodeError) as exc:
                invalid.append(f"{location}: invalid migration mapping: {exc}")
                continue
            if not mapped:
                invalid.append(f"{location}: migration span lacks exact original/edit byte coverage")
            else:
                migrated_spans += 1
                if any(start < edit["generatedEndByte"] and end > edit["generatedStartByte"]
                       for edit in metadata["edits"]):
                    edited_spans += 1
    if invalid:
        return issue("source-provenance", "fail", "; ".join(invalid[:8]), target)
    if unresolved:
        return issue("source-provenance", "blocked", "; ".join(unresolved[:8]), target)
    return issue("source-provenance", "pass", f"Verified {len(spans)} exact UTF-8 source spans"
                 + (f", including {migrated_spans} verified migration spans "
                    f"({edited_spans} touch named edits)" if migrated_spans else ""), target)


def _field_names(decl: dict) -> list[str]:
    original = decl.get("logicalEvidence") or {}
    fields = original.get("fields", []) if isinstance(original, dict) else []
    if not fields and isinstance(original, dict) and isinstance(original.get("evidence"), dict):
        # Reference entries are intentionally literal planned declarations;
        # their original projection inventory lives in retained raw evidence.
        fields = original["evidence"].get("fields", [])
    if not fields:
        fields = [field.get("evidence", field) for field in decl.get("fields", [])]
    return [field.get("name", "") for field in fields]


def _block_declarations(blocks: list) -> list[dict]:
    """Independently derive the ordered declaration index from block nodes."""
    found: list[dict] = []
    pending = list(reversed(blocks))
    while pending:
        block = pending.pop()
        if not isinstance(block, dict):
            raise ValueError("Document block is not an object")
        if block.get("kind") == "declaration":
            value = block.get("value")
            if not isinstance(value, dict):
                raise ValueError("Declaration block has no object value")
            found.append(value)
        if block.get("kind") == "attachedDeclarations":
            owner, attachments = block.get("owner"), block.get("attachments")
            if not isinstance(owner, dict) or not isinstance(attachments, list):
                raise ValueError("Attached declaration block has no owner or attachment array")
            found.append(owner)
            for attachment in attachments:
                value = attachment.get("declaration") if isinstance(attachment, dict) else None
                if not isinstance(value, dict):
                    raise ValueError("Declaration attachment has no object value")
                found.append(value)
        children = block.get("children", [])
        if not isinstance(children, list):
            raise ValueError("Document block children are not an array")
        pending.extend(reversed(children))
    return found


def _plan_declarations(plan: dict) -> list[dict]:
    """Validate v1 duplicate index or v2–6 blocks-only transport."""
    blocks = plan.get("blocks")
    if not isinstance(blocks, list):
        raise ValueError("No ordered blocks array")
    actual = _block_declarations(blocks)
    if plan.get("contractVersion") == 1:
        copied = plan.get("declarations")
        if not isinstance(copied, list) or copied != actual:
            raise ValueError("Version 1 declaration index disagrees with blocks")
    elif plan.get("contractVersion") in (2, 3, 4, 5, 6):
        if "declarations" in plan:
            raise ValueError("Versions 2–6 must not duplicate declarations outside blocks")
    else:
        raise ValueError(f"Unknown contractVersion {plan.get('contractVersion')!r}")
    return actual


def _compare_coverage(plan: dict, target: str) -> dict:
    """Audit the actual selected/rendered/fallback/omitted partition."""
    coverage = plan.get("coverage")
    if not isinstance(coverage, dict) or coverage.get("version") != 1:
        return issue("selection-coverage", "fail", "Missing coverage contract version 1", target)
    if coverage.get("selectionKnown") is not True or coverage.get("accountingComplete") is not True:
        return issue("selection-coverage", "fail",
                     "Source selection inventory is unknown or accounting is incomplete", target)
    names = ("selected", "rendered", "fallback", "unavailable", "omitted")
    if any(not isinstance(coverage.get(name), list) for name in names):
        return issue("selection-coverage", "fail", "Coverage partition is not five arrays", target)
    selected, rendered, fallback, unavailable, omitted = (coverage[name] for name in names)
    counts = coverage.get("counts")
    if not isinstance(counts, dict) or any(counts.get(name) != len(coverage[name]) for name in names):
        return issue("selection-coverage", "fail", "Coverage counts disagree with arrays", target)
    declarations = plan.get("declarations", [])
    if not isinstance(declarations, list):
        return issue("selection-coverage", "fail", "No declaration inventory", target)
    expected_count = snapshot(target)["declarations"]
    if len(rendered) + len(fallback) != len(declarations) or len(declarations) != expected_count:
        return issue("selection-coverage", "fail",
                     f"Emitted {len(rendered) + len(fallback)} occurrences for "
                     f"{len(declarations)} declarations; frozen count {expected_count}", target)
    if not all(isinstance(entry, dict) for group in (selected, rendered, fallback,
                                                     unavailable, omitted) for entry in group):
        return issue("selection-coverage", "fail", "Coverage entry is not an object", target)
    selection_keys = [entry.get("key") for entry in selected]
    if any(not isinstance(key, str) or not key for key in selection_keys) or \
            len(set(selection_keys)) != len(selection_keys):
        return issue("selection-coverage", "fail", "Selection keys are empty or repeated", target)
    if unavailable != [entry for entry in selected if entry.get("disposition") == "unavailable"] or \
            omitted != [entry for entry in selected if entry.get("disposition") == "omitted"]:
        return issue("selection-coverage", "fail", "Unavailable/omitted partition differs", target)
    if any(not entry.get("reason") for entry in unavailable + omitted):
        return issue("selection-coverage", "fail", "Omission has no source reason", target)
    emitted = rendered + fallback
    emitted_keys = [(entry.get("occurrenceKey"), entry.get("declarationId"),
                     entry.get("selectionKey")) for entry in emitted]
    plan_keys = [(entry.get("occurrenceKey"), entry.get("id"), entry.get("selectionKey"))
                 for entry in declarations]
    if len(set(emitted_keys)) != len(emitted_keys) or set(emitted_keys) != set(plan_keys):
        return issue("selection-coverage", "fail",
                     "Coverage occurrences do not exactly match planned declarations", target)
    selected_by_key = {entry["key"]: entry for entry in selected}
    for occurrence, declaration_id, selection_key in emitted_keys:
        selection = selected_by_key.get(selection_key)
        if (selection is None or selection.get("disposition") != "render" or
                selection.get("declarationId") not in (None, declaration_id)):
            return issue("selection-coverage", "fail",
                         f"Unselected or wrongly attributed occurrence {occurrence}", target)
    if any(entry.get("disposition") == "render" and
           sum(item[2] == entry["key"] for item in emitted_keys) != 1 for entry in selected):
        return issue("selection-coverage", "fail", "Rendered selection has no unique occurrence", target)
    diagnostics = plan.get("diagnostics")
    if (not isinstance(diagnostics, dict) or diagnostics.get("version") != 1 or
            not isinstance(diagnostics.get("entries"), list)):
        return issue("selection-coverage", "fail", "Missing versioned diagnostics", target)
    fallback_keys = {(entry["selectionKey"], entry["occurrenceKey"]) for entry in fallback}
    logged_fallbacks = {(entry.get("selectionKey"), entry.get("occurrenceKey"))
                        for entry in diagnostics["entries"] if isinstance(entry, dict) and
                        entry.get("code") == "presentation.fallback"}
    if fallback_keys != logged_fallbacks:
        return issue("selection-coverage", "fail",
                     "Generated Lean fallback is missing or misattributed in diagnostics", target)
    return issue("selection-coverage", "pass",
                 f"{len(selected)} selected; {len(rendered)} rendered, {len(fallback)} fallback, "
                 f"{len(unavailable)} unavailable, {len(omitted)} omitted; "
                 f"{len(declarations)} planned occurrences accounted for", target)


def _compare_plan(plan: dict, target: str, legacy_path: Path | None = None) -> list[dict]:
    expected = snapshot(target)
    reference_proofs = ({entry["name"]: bool(entry["hasSorry"])
                         for entry in snapshot("ckn-expressions")["entries"]}
                        if target == "ckn-reference" else {})
    results: list[dict] = []
    if plan.get("schema") != 3:
        return [issue("plan-schema", "fail", f"Expected schema 3, got {plan.get('schema')!r}", target)]
    if plan.get("contractVersion") not in (1, 2, 3, 4, 5, 6):
        return [issue("plan-contract", "fail",
                      f"Expected contractVersion 1–6, got {plan.get('contractVersion')!r}", target)]
    try:
        actual = _plan_declarations(plan)
    except ValueError as exc:
        return [issue("document-inventory", "fail", str(exc), target)]
    results.append(issue("plan-contract", "pass",
                         f"Schema 3 contractVersion {plan['contractVersion']}", target))
    results.append(_compare_coverage({**plan, "declarations": actual}, target))
    results.append(issue("document-inventory", "pass",
                         f"All {len(actual)} declarations derive once from ordered blocks", target))
    old = expected["entries"]
    actual_names = [entry.get("id", entry.get("name")) for entry in actual]
    old_names = [entry["name"] for entry in old]
    if actual_names == old_names:
        results.append(issue("declaration-order", "pass", f"All {len(old)} names agree", target))
    else:
        first = next((i for i, pair in enumerate(zip(actual_names, old_names)) if pair[0] != pair[1]),
                     min(len(actual_names), len(old_names)))
        results.append(issue("declaration-order", "fail",
                             f"Expected {len(old_names)}, got {len(actual_names)}; first mismatch at {first}: "
                             f"{actual_names[first:first+1]} vs {old_names[first:first+1]}", target))
    mismatches = []
    certified_types = 0
    for i, (new, prior) in enumerate(zip(actual, old)):
        original_kind = prior["kind"]
        planned_kind = new.get("kind")
        if target == "ckn-reference" or original_kind in {"notation", "abbrev", "instance"}:
            original = new.get("logicalEvidence") or {}
            evidence_kind = (original.get("evidence") or {}).get("kind") if isinstance(original, dict) else None
            if planned_kind != "literal" or new.get("sourceKind", evidence_kind) != original_kind:
                mismatches.append(f"{i}:{prior['name']} lost legacy kind {original_kind}")
        elif planned_kind != original_kind:
            mismatches.append(f"{i}:{prior['name']} kind {planned_kind!r} != {original_kind!r}")
        for key in ("leanType", "hasSorry"):
            expected_value = (reference_proofs.get(prior["name"], False)
                              if target == "ckn-reference" and key == "hasSorry"
                              else prior.get(key))
            if new.get(key) != expected_value:
                if (key == "leanType" and target == "navier-stokes" and
                        legacy_path is not None and
                        _navier_type_certificate(legacy_path, i, prior["name"],
                                                 expected_value, new.get(key))[0] == "pass"):
                    certified_types += 1
                    continue
                mismatches.append(f"{i}:{prior['name']} {key} {new.get(key)!r} != {expected_value!r}")
        if _field_names(new) != [field["name"] for field in prior["fields"]]:
            mismatches.append(f"{i}:{prior['name']} original field order or inventory differs")
    results.append(issue("source-semantics", "fail" if mismatches else "pass",
                         "; ".join(mismatches[:8]) if mismatches else
                         "Kinds, proof markers and original fields agree; Lean types exact" +
                         (f" except {certified_types} exact kernel-certified pair"
                          if certified_types else ""), target))
    results.append(_source_integrity(plan, target))
    return results


def _trace_events(value: Any) -> list[dict] | None:
    if isinstance(value, list) and all(isinstance(e, dict) for e in value):
        return value
    if isinstance(value, dict) and isinstance(value.get("trace"), list):
        return value["trace"]
    return None


def _compare_traces(folder: Path, target: str, declaration_count: int) -> dict:
    paths = [folder / "document.tex.trace.json", folder / "document.html.trace.json"]
    absent = [p.name for p in paths if not p.is_file()]
    if absent:
        return issue("renderer-trace", "blocked", f"Missing independent consumer traces: {', '.join(absent)}", target)
    try:
        left, right = (_trace_events(read_json(path)) for path in paths)
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        return issue("renderer-trace", "fail", f"Malformed trace: {exc}", target)
    if left is None or right is None:
        return issue("renderer-trace", "fail", "Trace must be an array of traversal events", target)
    if left != right:
        mismatch = next((i for i, pair in enumerate(zip(left, right)) if pair[0] != pair[1]),
                        min(len(left), len(right)))
        return issue("renderer-trace", "fail",
                     f"TeX and HTML diverge at event {mismatch}; lengths {len(left)} and {len(right)}", target)
    decls = [event for event in left if event.get("kind") == "declaration"]
    if len(decls) != declaration_count:
        return issue("renderer-trace", "fail", f"Trace has {len(decls)} of {declaration_count} declarations", target)
    return issue("renderer-trace", "pass", f"Both consumers agree on {len(left)} ordered events", target)


def _compare_legacy(path: Path, target: str) -> list[dict]:
    """Audit frozen visible text separately from the old JSON wire shape.

    The compact snapshot contains exact ordered root/field text and old
    per-entry structural hashes. A changed hash with identical captured text
    is still unreviewed, but is not falsely described as a mathematical text
    change: the new contract adds identities, source and logical structure.
    """
    declarations = iter_json_array(path, "declarations")
    expected = snapshot(target)["entries"]
    exact_review = _exact_review_ledger(target)
    ckn_target_unpack_verified = False
    if target == "ckn-targets":
        try:
            ckn_target_unpack_verified = (_compare_ckn_target_unpack(
                read_json(path.with_name("plan.json")))["status"] == "pass")
        except (OSError, KeyError, TypeError, ValueError, json.JSONDecodeError):
            pass
    kdv_parent_alias_verified = False
    if target == "kdv-targets":
        try:
            kdv_parent_alias_verified = (_compare_parent_alias(
                read_json(path.with_name("plan.json")), target)["status"] == "pass")
        except (OSError, KeyError, TypeError, ValueError, json.JSONDecodeError):
            pass
    reference_proofs = ({entry["name"]: bool(entry["hasSorry"])
                         for entry in snapshot("ckn-expressions")["entries"]}
                        if target == "ckn-reference" else {})
    keys = ("name", "nameTex", "title", "section", "kind", "isProp", "hasSorry",
            "doc", "leanType", "lhs", "type", "definition", "fields", "parameters",
            "parents", "logicalPresentation", "htmlMacros", "newPage")
    text_mismatches: list[str] = []
    reviewed_visible: list[str] = []
    wire_mismatches: list[str] = []
    raw_matches = 0
    normalized_matches = 0
    logical_matches = 0
    logical_additions = 0
    logical_mismatches = 0
    def tex_of(value: Any) -> str | None:
        return value.get("tex") if isinstance(value, dict) else None
    def has_fallback(node: Any) -> bool:
        if isinstance(node, list):
            return any(has_fallback(item) for item in node)
        if isinstance(node, dict):
            return node.get("kind") == "fallback" or any(has_fallback(item)
                                                              for item in node.values())
        return False
    semantic_roots = {"type", "lhs", "definition", "fields", "parameters",
                      "parents", "logicalPresentation"}
    authored_children = {"doc", "htmlMacros", "source", "sourceSpan"}
    def strip_transport(value: Any, semantic: bool = False) -> Any:
        """Remove only newly emitted, non-printing expression evidence.

        The frozen exporter never emitted these navigation keys. Restrict the
        adapter to TeX-bearing nodes reached through declaration formula and
        binder fields. Authored maps and prose are never normalized merely
        because they happen to contain a `tex` or `references` key. Fallback
        source, `typedTex`, `expandedFrom`, `kind`, `id`, `tex`, and logical
        layout remain under exact hash because they can affect visible output.
        """
        if isinstance(value, list):
            return [strip_transport(item, semantic) for item in value]
        if not isinstance(value, dict):
            return value
        return {key: strip_transport(item, semantic and key not in authored_children)
                for key, item in value.items()
                if not (semantic and isinstance(value.get("tex"), str) and
                        isinstance(item, list) and
                        (key == "references" or
                         key == "fragments" and not has_fallback(item)))}
    def hash_visible(value: Any) -> str:
        return digest(json.dumps(value, ensure_ascii=False, sort_keys=True,
                                 separators=(",", ":")).encode())
    declaration_count = 0
    for index, new in enumerate(declarations):
        declaration_count += 1
        if index >= len(expected):
            continue
        old = expected[index]
        fields = new.get("fields", [])
        shown = [{"name": f.get("name"), "nameTex": f.get("nameTex"),
                  "bindingTex": f.get("bindingTex"), "typeTex": tex_of(f.get("type"))}
                 for f in fields]
        visible = {key: new[key] for key in keys if key in new}
        # Reference entries in the frozen schema omitted `hasSorry` entirely.
        # The new source-aware export records the three CKN proof markers; audit
        # these against the independently frozen pretty export below instead.
        if target == "ckn-reference":
            visible.pop("hasSorry", None)
        raw_hash = hash_visible(visible)
        normalized_hash = hash_visible({key: strip_transport(item, key in semantic_roots)
                                        for key, item in visible.items()})
        if raw_hash == old.get("visiblePresentationSha256"):
            raw_matches += 1
        elif normalized_hash == old.get("visiblePresentationSha256"):
            normalized_matches += 1
        else:
            wire_mismatches.append(f"{index}:{old['name']} old JSON hash")
        comparisons = {
            "name": new.get("name"), "kind": new.get("kind"),
            "title": new.get("title"),
            "leanType": new.get("leanType"), "hasSorry": bool(new.get("hasSorry")),
            "typeTex": tex_of(new.get("type")),
            "definitionTex": tex_of(new.get("definition")),
            "fields": shown,
        }
        for key, value in comparisons.items():
            expected_value = (reference_proofs.get(old["name"], False)
                              if target == "ckn-reference" and key == "hasSorry" and
                              "hasSorry" in new
                              else old.get(key))
            if value != expected_value:
                if (key == "leanType" and target == "navier-stokes" and
                        _navier_type_certificate(path, index, old["name"],
                                                 expected_value, value)[0] == "pass"):
                    reviewed_visible.append(f"{index}:{old['name']}.leanType:kernel-equal")
                    continue
                if key in ("typeTex", "definitionTex") and _reviewed_root_pair(
                        exact_review, index, new, key, expected_value, value):
                    reviewed_visible.append(f"{index}:{old['name']}.{key}:exact-source-type-review")
                    continue
                if key in ("typeTex", "definitionTex") and _physical_break_only(expected_value, value):
                    reviewed_visible.append(f"{index}:{old['name']}.{key}:physical-break")
                    continue
                if key in ("typeTex", "definitionTex") and \
                        _paired_parenthesis_layout_only(expected_value, value):
                    reviewed_visible.append(f"{index}:{old['name']}.{key}:paired-delimiter-layout")
                    continue
                if (key == "typeTex" and target == "kdv-targets" and
                        _reviewed_kdv_ae_theorem(old["name"], expected_value, value)):
                    reviewed_visible.append(f"{index}:{old['name']}.{key}:source-ae-binder")
                    continue
                if key == "typeTex" and _reviewed_coarse_root(
                        target, old["name"], expected_value, value):
                    reviewed_visible.append(f"{index}:{old['name']}.{key}:explicit-real-coercion")
                    continue
                if key == "typeTex" and _reviewed_coarse_normed_phrase(
                        target, old["name"], expected_value, value):
                    reviewed_visible.append(f"{index}:{old['name']}.{key}:typed-space-phrase")
                    continue
                if key == "typeTex" and target == "ckn-expressions" and \
                        _reviewed_ckn_root(old["name"], expected_value, value):
                    reviewed_visible.append(f"{index}:{old['name']}.{key}:source-formula")
                    continue
                if key == "fields" and isinstance(expected_value, list) and isinstance(value, list):
                    if len(value) != len(expected_value):
                        text_mismatches.append(f"{index}:{old['name']} fields count "
                                               f"{len(value)} != {len(expected_value)}")
                    for field_index, (current_field, old_field) in enumerate(zip(value, expected_value)):
                        changed = []
                        for field_key in ("name", "nameTex", "bindingTex", "typeTex"):
                            old_part, new_part = old_field.get(field_key), current_field.get(field_key)
                            if old_part == new_part:
                                continue
                            field_name = old_field.get("name", f"field[{field_index}]")
                            if target == "navier-stokes" and _reviewed_navier_field(
                                    old["name"], field_name, field_key, old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}.{field_key}")
                            elif _reviewed_field_pair(
                                    exact_review, index, new, field_index,
                                    new["fields"][field_index], field_key,
                                    old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        f"{field_key}:exact-field-review")
                            elif (target == "navier-stokes" and field_key == "typeTex" and
                                  _reviewed_navier_fallback(
                                      new, new["fields"][field_index], old_part, new_part)):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        "typeTex:complete-fallback")
                            elif (target == "navier-stokes" and field_key == "typeTex" and
                                  _reviewed_navier_origin(
                                      new, new["fields"][field_index], old_part, new_part)):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        "typeTex:typed-base-grouping")
                            elif (target == "navier-stokes" and field_key == "typeTex" and
                                  _reviewed_navier_typed_field(
                                      new, new["fields"][field_index], old_part, new_part)):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        "typeTex:authored-type-marker")
                            elif target == "ckn-expressions" and _reviewed_ckn_inherited_field(
                                    old["name"], field_name, field_key, old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}.{field_key}")
                            elif target == "ckn-expressions" and _reviewed_ckn_field(
                                    old["name"], field_name, field_key, old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        f"{field_key}:source-formula")
                            elif target == "ckn-targets" and _reviewed_ckn_target_unpack_field(
                                    new, new["fields"][field_index], field_key,
                                    old_part, new_part, ckn_target_unpack_verified):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        f"{field_key}:verified-source-unpack")
                            elif target == "kdv-targets" and _reviewed_kdv_binding(
                                    old["name"], field_name, field_key, old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}.{field_key}"
                                                        ":unpack-grouping")
                            elif target == "kdv-targets" and _reviewed_kdv_parent_alias(
                                    old["name"], field_name, field_key, old_part, new_part,
                                    kdv_parent_alias_verified):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        f"{field_key}:authored-parent-alias")
                            elif _reviewed_coarse_field(
                                    target, old["name"], field_name, field_key, old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}.{field_key}"
                                                        ":source-notation")
                            elif field_key in ("bindingTex", "typeTex") and \
                                    _physical_break_only(old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        f"{field_key}:physical-break")
                            elif field_key in ("bindingTex", "typeTex") and \
                                    _paired_parenthesis_layout_only(old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        f"{field_key}:paired-delimiter-layout")
                            else:
                                changed.append(field_key)
                        if changed:
                            field_name = old_field.get("name", f"field[{field_index}]")
                            text_mismatches.append(f"{index}:{old['name']}.{field_name} "
                                                   f"{','.join(changed)}")
                else:
                    text_mismatches.append(f"{index}:{old['name']} {key}")
        if "logicalPresentation" in new:
            if old.get("logicalPresentationSha256") is None:
                logical_additions += 1
            else:
                logical_hash = hash_visible(strip_transport(new["logicalPresentation"], True))
                if logical_hash == old["logicalPresentationSha256"]:
                    logical_matches += 1
                else:
                    logical_mismatches += 1
                    wire_mismatches.append(f"{index}:{old['name']} old logical JSON hash")
        elif old.get("logicalPresentationSha256") is not None:
            logical_mismatches += 1
            wire_mismatches.append(f"{index}:{old['name']} missing old logical presentation")
    if declaration_count != len(expected):
        text_mismatches.append(f"count {declaration_count} != {len(expected)}")
        wire_mismatches.append(f"count {declaration_count} != {len(expected)}")
    visible = issue("legacy-visible-text", "fail" if text_mismatches else "pass",
                    "; ".join(text_mismatches[:20]) if text_mismatches else
                    f"All {len(expected)} ordered names, kinds, Lean types, proof markers, "
                    "titles and captured root/field TeX agree" +
                    (f" except {len(reviewed_visible)} exact source-reviewed presentation deltas"
                     if reviewed_visible else "") +
                    ("; reference proofs checked against frozen pretty export"
                     if target == "ckn-reference" else ""), target)
    visible["deltaCount"] = len(text_mismatches)
    visible["reviewedDeltas"] = reviewed_visible
    wire = issue("legacy-wire-diagnostic", "blocked" if wire_mismatches else "pass",
                 (f"Old JSON hashes: {raw_matches} raw exact, {normalized_matches} "
                  f"expression-transport-only, {len(wire_mismatches)} structurally different; "
                  f"logical trees: {logical_matches} old-hash exact, "
                  f"{logical_additions} new, {logical_mismatches} different" +
                  (f"; first: {'; '.join(wire_mismatches[:8])}" if wire_mismatches else "")), target)
    wire["diagnosticOnly"] = True
    wire["unreviewedDifferences"] = len(wire_mismatches)
    wire["logicalMismatchCount"] = logical_mismatches
    wire["logicalOldHashMatches"] = logical_matches
    wire["logicalAdditions"] = logical_additions
    return [visible, wire]


def _compare_navier_type_equivalence(path: Path) -> dict:
    target = "navier-stokes"
    if not path.is_file():
        return issue("navier-kernel-type-equivalence", "blocked", "Legacy export is missing", target)
    expected = snapshot(target)["entries"][NAVIER_TYPE_PAIR["index"]]
    actual = next((entry for index, entry in enumerate(iter_json_array(path, "declarations"))
                   if index == NAVIER_TYPE_PAIR["index"]), None)
    if not isinstance(actual, dict):
        return issue("navier-kernel-type-equivalence", "fail",
                     "Named theorem is absent at frozen index 246", target)
    status, detail = _navier_type_certificate(
        path, NAVIER_TYPE_PAIR["index"], actual.get("name"),
        expected.get("leanType"), actual.get("leanType"))
    return issue("navier-kernel-type-equivalence", status, detail, target)


def _compare_frozen_bodies(path: Path, target: str) -> dict:
    """Check old visible definition bodies where a full original export exists.

    Compact snapshots capture root and field TeX, but not these body strings.
    Only the two CKN exports have full pinned original JSON. The reference
    export is source-literal and is audited by `_compare_reference_literal`.
    Never infer a body expectation from a newly generated renderer artifact.
    """
    gate = "frozen-definition-bodies"
    if target != "ckn-expressions":
        result = issue(gate, "pass", "No full old pretty-export body oracle; "
                       "captured root/field TeX and source/renderer gates apply", target)
        result["availableOldBodies"] = 0
        result["limitation"] = "No full original pretty-export definition bodies were captured"
        return result
    frozen_path = CORPUS / "golden/analysisdefs/output/pdf/ckn-expressions.json"
    try:
        frozen = read_json(frozen_path)["declarations"]
        current = read_json(path)["declarations"]
    except (OSError, KeyError, TypeError, json.JSONDecodeError) as exc:
        return issue(gate, "fail", f"Cannot read original/current body text: {exc}", target)
    if not isinstance(frozen, list) or not isinstance(current, list) or len(frozen) != len(current):
        return issue(gate, "fail", "Original/current declaration inventories differ", target)
    mismatches: list[str] = []
    reviewed: list[str] = []
    checked = 0
    pinned_source = (CORPUS / "analysisdefs/examples/CKN.lean").read_text(encoding="utf-8")
    for index, (old, new) in enumerate(zip(frozen, current)):
        if old.get("name") != new.get("name"):
            mismatches.append(f"{index}: declaration identity differs")
            continue
        old_definition = old.get("definition")
        if not isinstance(old_definition, dict):
            continue
        old_body = old_definition.get("body")
        if not isinstance(old_body, dict) or not isinstance(old_body.get("tex"), str):
            continue
        checked += 1
        new_definition = new.get("definition")
        new_body = new_definition.get("body") if isinstance(new_definition, dict) else None
        new_tex = new_body.get("tex") if isinstance(new_body, dict) else None
        if new_tex != old_body["tex"]:
            if (_physical_break_only(old_body["tex"], new_tex) or
                    _paired_parenthesis_layout_only(old_body["tex"], new_tex)):
                reviewed.append(f"{old['name']}:physical-break")
                continue
            old_hash = digest(old_body["tex"].encode())
            new_hash = digest(new_tex.encode()) if isinstance(new_tex, str) else None
            baseline_tex = _strip_product_hints(new_tex) if isinstance(new_tex, str) else None
            if (old["name"] == "CKNChallenge.SatisfiesLocalEnergyInequality" and
                    isinstance(baseline_tex, str) and
                    baseline_tex.count(r"\Bigl(") == 1 and
                    baseline_tex.count(r"\Bigr)") == 1):
                baseline_tex = baseline_tex.replace(r"\Bigl(", r"\left(").replace(
                    r"\Bigr)", r"\right)")
            approval = REVIEWED_CKN_BODIES.get(old["name"])
            if (approval and old_hash == approval["old"] and
                    baseline_tex is not None and
                    (new_hash == approval["new"] or
                     digest(baseline_tex.encode()) ==
                     approval["new"]) and
                    all(fragment in pinned_source for fragment in approval["source"])):
                reviewed.append(old["name"])
            else:
                mismatches.append(f"{index}:{old['name']}.definition.body.tex "
                                  f"old={old_hash[:12]} new={new_hash[:12] if new_hash else 'missing'}")
    result = issue(gate, "fail" if mismatches else "pass",
                   "; ".join(mismatches[:12]) if mismatches else
                   f"All {checked} full frozen definition body TeX strings agree "
                   f"or match {len(reviewed)} exact source-reviewed deltas", target)
    result["availableOldBodies"] = checked
    result["bodyDeltaCount"] = len(mismatches)
    result["reviewedBodyDeltas"] = reviewed
    return result


def _compare_named_fallback(path: Path, target: str) -> dict:
    """Check the one source-proven Navier proof argument elision exactly."""
    gate = "navier-mixed-error-fallback"
    if target != "navier-stokes":
        return issue(gate, "pass", "Named Navier proof fallback does not occur in this target", target)
    found = []
    for index, declaration in enumerate(iter_json_array(path, "declarations")):
        if not isinstance(declaration, dict) or \
                declaration.get("name") != "NavierStokes.NaturalProfile.ProfileFamily":
            continue
        for field in declaration.get("fields", []):
            if isinstance(field, dict) and field.get("name") == "mixed_error":
                found.append((index, declaration, field))
    if len(found) != 1:
        return issue(gate, "fail", f"Expected one named mixed_error field, found {len(found)}", target)
    index, declaration, field = found[0]
    source_span = declaration.get("sourceSpan") or {}
    authored = source_span.get("text", "") if isinstance(source_span, dict) else ""
    expression = field.get("type") or {}
    fallback = expression.get("leanSource", "") if isinstance(expression, dict) else ""
    fallback_sources = expression.get("fallbackSources", []) if isinstance(expression, dict) else []
    printed = expression.get("tex", "") if isinstance(expression, dict) else ""
    source_copies = (isinstance(fallback_sources, list) and len(fallback_sources) >= 1 and
                     all(isinstance(item, str) and
                         item.count("d.coefficients.epsilon_pos") == 2 and "⋯" not in item
                         for item in fallback_sources))
    valid = (isinstance(authored, str) and authored.count("d.coefficients.epsilon_pos") == 2 and
             isinstance(fallback, str) and fallback.count("referenceCoefficients") == 2 and
             fallback.count("d.coefficients.epsilon_pos") == 2 and "⋯" not in fallback and
             source_copies and isinstance(printed, str) and "\\char8943{}" not in printed)
    result = issue(gate, "pass" if valid else "fail",
                   "Both authored proof arguments survive in the shared fallback" if valid else
                   f"{index}:mixed_error fallback elides one or both authored "
                   "d.coefficients.epsilon_pos arguments", target)
    result["sourceProofArguments"] = authored.count("d.coefficients.epsilon_pos") if isinstance(authored, str) else 0
    result["fallbackProofArguments"] = fallback.count("d.coefficients.epsilon_pos") if isinstance(fallback, str) else 0
    return result


def _compare_reference_literal(path: Path) -> dict:
    """Keep CKN source-mode text exact across one documented source migration."""
    target = "ckn-reference"
    try:
        current = read_json(path)["declarations"]
        frozen = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-reference.json")["declarations"]
    except (OSError, KeyError, TypeError, json.JSONDecodeError) as exc:
        return issue("reference-source-literal-parity", "fail",
                     f"Cannot read literal reference source: {exc}", target)
    if not isinstance(current, list) or len(current) != len(frozen):
        return issue("reference-source-literal-parity", "fail",
                     f"Expected {len(frozen)} ordered source entries, got "
                     f"{len(current) if isinstance(current, list) else type(current).__name__}", target)
    if frozen[11].get("name") != "CKNChallenge.NSEData":
        return issue("reference-source-literal-parity", "fail",
                     "Pinned reference selection 11 is no longer NSEData", target)
    anchor = 'tex "Navier–Stokes data", '
    if not frozen[11].get("source", "").startswith('@[' + anchor):
        return issue("reference-source-literal-parity", "fail",
                     "Pinned NSEData source lacks the reviewed selection anchor", target)
    differences = []
    for index, (new, old) in enumerate(zip(current, frozen)):
        expected_source = (old["source"].replace(anchor, "", 1)
                           if index == 11 else old.get("source"))
        if new.get("name") != old.get("name"):
            differences.append(f"{index}: declaration identity changed")
        for key in ("source", "writtenAs", "label", "doc", "fields"):
            expected_value = expected_source if key == "source" else old.get(key)
            if new.get(key) != expected_value:
                differences.append(f"{index}:{old['name']} {key}")
        line_shift = 1 if index > 11 else 0
        for key in ("line", "endLine"):
            expected_line = old.get(key)
            if isinstance(expected_line, int):
                expected_line += line_shift
            if new.get(key) != expected_line:
                differences.append(f"{index}:{old['name']} {key}")
    return issue("reference-source-literal-parity", "fail" if differences else "pass",
                 "; ".join(differences[:12]) if differences else
                 "All 31 source slices and Written as previews agree; only the pinned "
                 "NSEData selection moves and 19 later line pairs shift by one", target)


def _scope_labels(logical: Any) -> list[str]:
    labels: list[str] = []
    while isinstance(logical, dict) and logical.get("kind") in ("scope", "assumption"):
        label = logical.get("label")
        labels.append("Assume that" if label == "If" else label)
        logical = logical.get("body")
    return labels


def _scope_tex_equal(old: Any, new: Any) -> bool:
    """Ignore only independently tested, glyph-preserving layout hints."""
    return (isinstance(old, str) and isinstance(new, str) and
            (old == new or _physical_break_only(old, new) or
             _paired_parenthesis_layout_only(old, new)))


def _carried_propositions_match(old_scope: dict, new_scope: dict) -> bool:
    """Verify an ordinary `If` whose premises moved into proof bindings."""
    old_parts = old_scope.get("premises", [])
    old_bindings = old_scope.get("bindings", [])
    new_bindings = new_scope.get("bindings", [])
    if (old_scope.get("label") != "If" or new_scope.get("kind") != "scope" or
            not old_parts or new_scope.get("premises") or
            len(old_parts) != len(old_bindings) or
            len(old_bindings) != len(new_bindings)):
        return False
    for before, after in zip(old_bindings, new_bindings):
        old_type = before.get("type") or {}
        formula = after.get("formula")
        if (before.get("id") != after.get("id") or
                not isinstance(formula, dict) or
                not _scope_tex_equal(old_type.get("tex"), formula.get("tex")) or
                old_type.get("references", []) != formula.get("references", [])):
            return False
    return True


def _premise_equivalent(old: Any, new: Any) -> bool:
    """Compare one legacy/plan premise without transport keys or layout hints."""
    if not isinstance(old, dict) or not isinstance(new, dict):
        return False
    kind = old.get("kind")
    if kind == "formula" and new.get("kind") == "formula":
        before, after = old.get("expr"), new.get("expr")
        return (isinstance(before, dict) and isinstance(after, dict) and
                _scope_tex_equal(before.get("tex"), after.get("tex")) and
                before.get("references", []) == after.get("references", []))
    if kind == "scope" and new.get("kind") in ("scope", "assumption"):
        if old.get("label") != new.get("label"):
            return False
        before, after = old.get("bindings", []), new.get("bindings", [])
        if len(before) != len(after):
            return False
        for left, right in zip(before, after):
            left_tex = ((left.get("type") or {}).get("tex") if old.get("label") == "If"
                        else left.get("bindingTex"))
            if ((left.get("id") or "") != (right.get("id") or "") or
                    not _scope_tex_equal(left_tex, right.get("tex"))):
                return False
            if old.get("label") == "If":
                old_type = left.get("type") or {}
                formula = right.get("formula")
                if (not isinstance(formula, dict) or
                        not _scope_tex_equal(old_type.get("tex"), formula.get("tex")) or
                        old_type.get("references", []) != formula.get("references", [])):
                    return False
        left_parts, right_parts = old.get("premises", []), new.get("premises", [])
        parts_equal = ((len(left_parts) == len(right_parts) and
                        all(_premise_equivalent(left, right)
                            for left, right in zip(left_parts, right_parts))) or
                       _carried_propositions_match(old, new))
        return (parts_equal and
                _premise_equivalent(old.get("body"), new.get("body")))
    if kind == "group" and new.get("kind") == "group":
        left_parts, right_parts = old.get("children", []), new.get("children", [])
        label_equal = (old.get("label") == new.get("label") or
                       old.get("role") == new.get("role") == "sequence" and
                       old.get("label") == "The following hold" and
                       new.get("label") == "")
        return (label_equal and
                old.get("role") == new.get("role") and
                len(left_parts) == len(right_parts) and
                all(_premise_equivalent(left, right)
                    for left, right in zip(left_parts, right_parts)))
    return False


def _scope_semantic_errors(old_logical: Any, new_logical: Any) -> list[str]:
    """Require the main quantified chain and converted assumptions to agree."""
    errors: list[str] = []
    level = 0
    while isinstance(old_logical, dict) and old_logical.get("kind") == "scope":
        if not isinstance(new_logical, dict) or new_logical.get("kind") not in ("scope", "assumption"):
            errors.append(f"level {level}: missing scope or assumption")
            break
        label = old_logical.get("label")
        if new_logical.get("label") != label:
            errors.append(f"level {level}: {label!r} became {new_logical.get('label')!r}")
            break
        before = old_logical.get("bindings", [])
        after = new_logical.get("bindings", [])
        if not isinstance(before, list) or not isinstance(after, list) or len(before) != len(after):
            errors.append(f"level {level}: binding count changed")
            break
        for position, (old_binding, new_binding) in enumerate(zip(before, after)):
            if not isinstance(old_binding, dict) or not isinstance(new_binding, dict):
                errors.append(f"level {level}: malformed binding {position}")
                continue
            old_tex = ((old_binding.get("type") or {}).get("tex") if label == "If"
                       else old_binding.get("bindingTex"))
            if not _scope_tex_equal(old_tex, new_binding.get("tex")):
                errors.append(f"level {level}: binding {position} TeX changed")
            old_id = old_binding.get("id")
            if old_id and old_id != new_binding.get("id"):
                errors.append(f"level {level}: binding {position} identity changed")
            old_sources = old_binding.get("sources") or []
            if old_sources:
                original = new_binding.get("originalBinding") or {}
                new_sources = original.get("sources") or []
                if ([item.get("id") for item in old_sources] !=
                        [item.get("id") for item in new_sources]):
                    errors.append(f"level {level}: binding {position} source order changed")
            if label == "If":
                old_type = old_binding.get("type") or {}
                formula = new_binding.get("formula")
                if (not isinstance(formula, dict) or
                        not _scope_tex_equal(old_type.get("tex"), formula.get("tex")) or
                        old_type.get("references", []) != formula.get("references", [])):
                    errors.append(f"level {level}: proof-binding formula {position} changed")
        old_premises = old_logical.get("premises", [])
        new_premises = new_logical.get("premises", [])
        if not old_premises and new_premises:
            errors.append(f"level {level}: unexpected new premises")
        if new_logical.get("kind") == "assumption":
            if label != "If" or not old_premises:
                errors.append(f"level {level}: assumption has no authored premise group")
            elif len(old_premises) != len(new_premises):
                errors.append(f"level {level}: assumption premise count changed")
            else:
                for position, (old_part, new_part) in enumerate(zip(old_premises, new_premises)):
                    if not _premise_equivalent(old_part, new_part):
                        errors.append(f"level {level}: assumption premise {position} changed")
        elif old_premises:
            # An ordinary `If` may carry the complete proposition in each
            # proof binding's formula. Legacy groups can show the same
            # conjunction/alternatives as separate presentation nodes. The
            # authoritative old binding type preserves the full proposition.
            if not new_premises and _carried_propositions_match(old_logical, new_logical):
                pass
            elif len(old_premises) != len(new_premises) or any(
                    not _premise_equivalent(before_part, after_part)
                    for before_part, after_part in zip(old_premises, new_premises)):
                errors.append(f"level {level}: scope premise changed")
        old_logical = old_logical.get("body")
        new_logical = new_logical.get("body")
        level += 1
    return errors


def _compare_scope_translation(legacy: dict | Path, plan: dict,
                               target: str) -> tuple[dict | None, int]:
    """Check quantified theorem, proposition-definition and proof-field chains."""
    old = (iter_json_array(legacy, "declarations") if isinstance(legacy, Path)
           else legacy.get("declarations", []))
    new = _plan_declarations(plan)
    checked = 0
    errors = []
    for index, (before, after) in enumerate(zip(old, new)):
        candidates = []
        if before.get("kind") == "theorem":
            candidates.append(("type", (before.get("type") or {}).get("logical"),
                               after.get("displayBody")))
        definition = before.get("definition") or {}
        if before.get("kind") == "definition" and definition.get("isProp"):
            body = definition.get("presentation") or definition.get("body") or {}
            candidates.append(("definition", body.get("logical"), after.get("displayBody")))
        shown_fields = {field.get("name"): field for field in after.get("fields", [])}
        for field in before.get("fieldPresentation") or before.get("fields", []):
            if field.get("isProp") and not field.get("parent"):
                shown = shown_fields.get(field.get("name"), {})
                candidates.append(("field." + field["name"],
                                   (field.get("type") or {}).get("logical"), shown.get("body")))
        for path, original, consumed_body in candidates:
            labels = _scope_labels(original)
            if not labels:
                continue
            checked += 1
            location = f"{index}:{before.get('name')}.{path}"
            consumed = _scope_labels(consumed_body)
            if consumed[:len(labels)] != labels:
                errors.append(f"{location} {labels!r} became {consumed!r}")
            for error in _scope_semantic_errors(original, consumed_body):
                errors.append(f"{location} {error}")
    if not checked:
        return None, 0
    return issue("nested-scope-parity", "fail" if errors else "pass",
                 "; ".join(errors[:8]) if errors else
                 f"Preserved {checked} quantified theorem/definition/field chains, ordered bindings, "
                 "and complete assumption propositions/references", target), checked


def _compare_ckn_inherited_view(plan_path: Path, legacy_path: Path) -> dict:
    """Require the separate constructor/receiver audit behind FB-08 display.

    Exact old/new TeX alone would not prove that the inherited parent proof
    fields and original receiver survive in the typed plan.
    """
    target = "ckn-expressions"
    if not plan_path.is_file() or not legacy_path.is_file():
        return issue("ckn-inheritance", "blocked", "Plan or legacy export is missing", target)
    command = [sys.executable, str(ROOT / "tests/printer_structure/verify_ckn_inheritance.py"),
               str(plan_path.resolve()), str(legacy_path.resolve())]
    try:
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                                timeout=30, check=False,
                                env={**os.environ, "PYTHONOPTIMIZE": "0"})
    except (OSError, subprocess.TimeoutExpired) as exc:
        return issue("ckn-inheritance", "fail", f"Independent audit did not run: {exc}", target)
    if result.returncode:
        detail = (result.stderr or result.stdout).strip().splitlines()
        return issue("ckn-inheritance", "fail",
                     f"Independent audit failed: {(detail[-1] if detail else 'no diagnostic')[:300]}",
                     target)
    try:
        evidence = json.loads(result.stdout)
    except json.JSONDecodeError as exc:
        return issue("ckn-inheritance", "fail", f"Audit emitted invalid JSON: {exc}", target)
    if (evidence.get("declaration") != "CKNChallenge.LocalWeakNSESolution" or
            evidence.get("passed") != 50 or evidence.get("contractVersion") not in (1, 2, 3, 4, 5, 6)):
        return issue("ckn-inheritance", "fail", f"Unexpected audit result: {evidence!r}", target)
    return issue("ckn-inheritance", "pass",
                 "50 independent source, receiver, proof-field and exact-display assertions", target)


def _compare_parent_alias(plan: dict, target: str) -> dict:
    """Require authored projection aliases without losing parent components."""
    gate = "parent-projection-alias"
    cases = {
        "ckn-expressions": (
            "CKNChallenge.LocalWeakNSESolution", "CKNChallenge.NSEData", "(u,D_xu,p,f)",
            ("isOpenSpace", "isOpenTime", "ordConnectedTime", "u", "Dxu", "p", "f",
             "weakDerivative"), None, None,
        ),
        "ckn-targets": (
            "Targets.CKN.SuitableWeakSolution", "AnalysisDefs.Fluids.NavierStokes.NSEData",
            "(u,D_xu,p,f)",
            ("isOpenSpace", "isOpenTime", "ordConnectedTime", "u", "Dxu", "p", "f",
             "weakDerivative"), "suitable",
            r"data\text{ is a suitable weak solution}\allowbreak\text{ on }"
            r"\Omega\times I\allowbreak\text{ with viscosity }\nu"
            r"\allowbreak\text{ and force exponent }q",
        ),
        "kdv-targets": (
            "AnalysisDefsTargets.KdV.H1Solution", "AnalysisDefsTargets.KdV.KdVData",
            "(u,D_xu)",
            ("u", "Dxu", "weakDerivative"), "regularity",
            r"\mathit{data}\text{ has }H^1\text{ regularity}",
        ),
    }
    name, parent_name, components, parent_names, field_name, expected_body = cases[target]
    source = (_ckn_source() if target == "ckn-expressions" else
              (CORPUS / "projects/analysisdefs/AnalysisDefsTargets" /
               ("CKN.lean" if target == "ckn-targets" else "KdV.lean")).read_text(
                   encoding="utf-8"))
    if source is None or (target == "ckn-expressions" and
                          'attribute [tex_name "data"] LocalWeakNSESolution.toNSEData' in source):
        return issue(gate, "fail", "Main CKN source unexpectedly defines a parent alias", target)
    if target == "ckn-targets" and \
            'attribute [tex_name "data"] SuitableWeakSolution.toNSEData' not in source:
        return issue(gate, "fail", "CKN target authored alias is missing", target)
    if target == "kdv-targets" and \
            'attribute [tex_name r"\\mathit{data}"] H1Solution.toKdVData' not in source:
        return issue(gate, "fail", "KdV authored alias is missing", target)
    declarations = _plan_declarations(plan)
    selected = [item for item in declarations if item.get("name") == name]
    if len(selected) != 1:
        return issue(gate, "fail", f"Expected one {name}, found {len(selected)}", target)
    declaration = selected[0]
    parents = declaration.get("parents")
    if not isinstance(parents, list) or len(parents) != 1:
        return issue(gate, "fail", "Expected one inherited parent", target)
    parent = parents[0]
    actual_components = parent.get("components", {}).get("tex")
    evidence_parents = declaration.get("logicalEvidence", {}).get("parents", [])
    if len(evidence_parents) != 1 or parent.get("fields") != []:
        return issue(gate, "fail", "Expected reference-only parent with retained source evidence", target)
    names = tuple(field.get("name") for field in evidence_parents[0].get("fields", []))
    if parent.get("name") != parent_name or actual_components != components or names != parent_names:
        return issue(gate, "fail", "Inherited component tuple or field identities changed", target)
    expected_receiver = {"ckn-targets": "data", "kdv-targets": r"\mathit{data}"}.get(target)
    receiver = parent.get("receiver")
    if expected_receiver is not None:
        parent_fields = [field for field in declaration.get("logicalEvidence", {}).get("fields", [])
                         if field.get("parent")]
        binder_id = parent_fields[0].get("binderId") if len(parent_fields) == 1 else None
        if (not isinstance(receiver, dict) or receiver.get("tex") != expected_receiver or
                not binder_id or receiver.get("references") != [binder_id] or
                not receiver.get("fragments")):
            return issue(gate, "fail", "Authored parent alias lacks its visible receiver binding/navigation", target)
    elif receiver is not None:
        return issue(gate, "fail", "Parent acquired an unauthored receiver alias", target)
    if field_name is not None:
        fields = [field for field in declaration.get("fields", [])
                  if field.get("name") == field_name]
        actual = fields[0].get("body", {}).get("expr", {}).get("tex") if len(fields) == 1 else None
        if actual != expected_body:
            return issue(gate, "fail",
                         f"{field_name} displays {actual!r}, expected authored parent alias", target)
    return issue(gate, "pass", "Authored alias and inherited component identities agree", target)


def _compare_ckn_target_unpack(plan: dict) -> dict:
    """Verify that five displayed fields bind the source's unpacked data."""
    target, gate = "ckn-targets", "ckn-target-unpack"
    source = CORPUS / "projects/analysisdefs/AnalysisDefsTargets/CKN.lean"
    if (file_digest(source) !=
            "76f6e243b7b0d4862baf029db3fdc233ba77edf34cbc0bc9a70004eec0f2c38d" or
            "unpack data as ⟨_, _, _, u, Dₓu, p, f, _⟩" not in
            source.read_text(encoding="utf-8")):
        return issue(gate, "fail", "Pinned source unpack is missing or changed", target)
    selected = [item for item in _plan_declarations(plan)
                if item.get("name") == "Targets.CKN.HasEnergyRegularityOn"]
    if len(selected) != 1:
        return issue(gate, "fail", f"Expected one energy declaration, found {len(selected)}", target)
    declaration = selected[0]
    context = declaration.get("context", [])
    data = [item for item in context if item.get("originalBinding", {}).get("name") == "data"]
    if len(data) != 1 or data[0].get("tex") != \
            r"(u,D_{x}u,p,f)\in \mathsf{Data}(\Omega,\allowbreak I)":
        return issue(gate, "fail", "Data tuple context is absent or changed", target)
    components = {}
    pending = list(data[0]["originalBinding"]["display"].get("fragments", []))
    while pending:
        node = pending.pop()
        if not isinstance(node, dict):
            continue
        children = node.get("children", [])
        if (node.get("kind") == "reference" and len(children) == 1 and
                isinstance(children[0], dict) and children[0].get("kind") == "text" and
                children[0].get("tex") in ("u", r"D_{x}u", "p", "f")):
            components[children[0]["tex"]] = node.get("target", {}).get("bindingId")
        pending.extend(children)
    if set(components) != {"u", r"D_{x}u", "p", "f"} or \
            len(set(components.values())) != 4 or None in components.values():
        return issue(gate, "fail", "Unpacked component bindings are missing or aliased", target)
    expected = {
        "velocityTimeBound": "u", "velocityMemLp": "u",
        "gradientMemLp": r"D_{x}u", "pressureMemLp": "p", "forceMemLp": "f",
    }
    fields = declaration.get("fields", [])
    if [field.get("name") for field in fields] != list(expected):
        return issue(gate, "fail", "Five source fields are missing or reordered", target)
    available = {item.get("id") for item in context} | set(components.values())
    for field in fields:
        expression = field.get("body", {}).get("expr", {})
        references = expression.get("references")
        wanted = components[expected[field["name"]]]
        if (not isinstance(references, list) or wanted not in references or
                not set(references) <= available or
                not isinstance(expression.get("tex"), str) or
                not expression["tex"].startswith(
                    (r"\operatorname*{ess\,sup}" if field["name"] == "velocityTimeBound"
                     else expected[field["name"]]))):
            return issue(gate, "fail", f"{field['name']} has an unbound or wrong data component", target)
    return issue(gate, "pass", "All five fields use source-unpacked, context-bound components", target)


def _compare_navier_corrected_lambda(plan: dict, folder: Path | None = None) -> dict:
    """Keep the authored amplitude lambda visible in the actual selected plan."""
    target, gate = "navier-stokes", "navier-corrected-lambda"
    source = CORPUS / "projects/analysisdefs/AnalysisDefsTargets/NavierStokes.lean"
    authored = (
        "noncomputable def corrected (a : WaveCoefficients D) (s : StripData D)\n"
        "    (d : GraphDirections D) (ψ : ℕ → D → ℝ) : WaveCoefficients D :=\n"
        "  (a.withCutoff ψ).addAmplitude ((a.withCutoff ψ).curlCorrection s d)"
    )
    if (file_digest(source) !=
            "fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca" or
            authored not in source.read_text(encoding="utf-8") or
            "{a with amplitude := fun n x => a.amplitude n x + f n x}" not in
            source.read_text(encoding="utf-8")):
        return issue(gate, "fail", "Pinned corrected/addAmplitude source changed", target)
    name = "NavierStokes.LinearWaveBounds.WaveCoefficients.corrected"
    selected = [item for item in _plan_declarations(plan) if item.get("name") == name]
    if len(selected) != 1 or selected[0].get("source", {}).get("text") != authored:
        return issue(gate, "fail", "Corrected definition or exact source span is missing", target)
    equation = selected[0].get("displayBody", {}).get("expr", {}).get("equation", {})
    rhs = equation.get("rhs", {})
    tex = rhs.get("tex")
    lambda_tex = (
        r"\mathit{amplitude}:=(n : \mathbb{N}, x : D) \mapsto "
        r"\mathit{amplitude}(a_{\psi}(a,\allowbreak \psi))(n,\allowbreak x) + "
        r"r_{\mathrm{curl}}(a_{\psi}(a,\allowbreak \psi),\allowbreak s,"
        r"\allowbreak d,\allowbreak n,\allowbreak x)"
    )
    # The native constructor layout may put only the field value on the next
    # aligned row. Both spellings retain the identical authored lambda after
    # the caption; no other TeX or mathematical normalization is permitted.
    split_lambda_tex = lambda_tex.replace(
        r"\mathit{amplitude}:=(n", r"\mathit{amplitude}:=\\&\quad (n")
    visible_lambdas = [candidate for candidate in (lambda_tex, split_lambda_tex)
                       if isinstance(tex, str) and tex.count(candidate) == 1]
    if (not isinstance(tex, str) or len(visible_lambdas) != 1 or
            rhs.get("leanFallback") is not None or not rhs.get("fragments")):
        return issue(gate, "fail", "Amplitude lambda or curl correction is blank or incomplete", target)
    references: set[str] = set()
    pending = [rhs.get("fragments")]
    while pending:
        node = pending.pop()
        if isinstance(node, list):
            pending.extend(node)
        elif isinstance(node, dict):
            if node.get("kind") == "reference":
                referred = node.get("target", {}).get("declaration")
                if isinstance(referred, str):
                    references.add(referred)
            pending.extend(node.get("children", []))
    required = {
        "NavierStokes.LinearWaveBounds.WaveCoefficients.withCutoff",
        "NavierStokes.LinearWaveBounds.WaveCoefficients.amplitude",
        "NavierStokes.LinearWaveBounds.WaveCoefficients.curlCorrection",
    }
    if not required <= references:
        return issue(gate, "fail", "Lambda lost source-linked coefficient references", target)
    if folder is not None:
        for fmt in ("tex", "html"):
            trace_path = folder / f"document.{fmt}.trace.json"
            if not trace_path.is_file():
                return issue(gate, "blocked", f"Missing {fmt} consumer trace", target)
            try:
                events = _trace_events(read_json(trace_path))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                return issue(gate, "fail", f"Invalid {fmt} trace: {exc}", target)
            if events is None:
                return issue(gate, "fail", f"Malformed {fmt} trace", target)
            starts = [i for i, event in enumerate(events)
                      if event.get("kind") == "declaration" and event.get("id") == name]
            if len(starts) != 1:
                return issue(gate, "fail", f"Expected one {fmt} corrected declaration", target)
            start = starts[0]
            end = next((i for i in range(start + 1, len(events))
                        if events[i].get("kind") == "declaration"), len(events))
            formulas = [event for event in events[start + 1:end]
                        if event.get("kind") == "formula" and
                        str(event.get("path", "")).endswith("/displayBody/expr")]
            if (len(formulas) != 1 or not isinstance(formulas[0].get("tex"), str) or
                    len(visible_lambdas) != 1 or
                    formulas[0]["tex"].count(visible_lambdas[0]) != 1 or
                    tex not in formulas[0]["tex"]):
                return issue(gate, "fail", f"{fmt} consumer omitted the amplitude lambda", target)
    return issue(gate, "pass",
                 "Source-backed amplitude lambda and curl correction reach both consumers", target)


def _migration_fidelity(rows: list[dict], target: str) -> dict:
    """Require independent source, formal, visible and consumer evidence.

    The historical whole-entry JSON hash is a wire-format diagnostic. A new
    typed contract may add identity, source spans and logical structure while
    retaining the same mathematics. This gate does not use that whole-entry
    hash as a proxy for equality. It does require every captured old visible
    string, old logical hash where one exists, full CKN body when captured,
    exact Lean declaration inventory, pinned source and both consumed traces.
    """
    gate = "legacy-migration-fidelity"
    required = ("legacy-visible-text", "frozen-definition-bodies",
                "navier-mixed-error-fallback",
                "plan-contract", "selection-coverage", "document-inventory",
                "declaration-order", "source-semantics", "source-provenance",
                "renderer-trace")
    if target == "ckn-reference":
        required += ("reference-source-literal-parity",)
    if target == "ckn-expressions":
        required += ("ckn-inheritance",)
    if target in ("ckn-expressions", "ckn-targets", "kdv-targets"):
        required += ("parent-projection-alias",)
    if target == "ckn-targets":
        required += ("ckn-target-unpack",)
    if target == "navier-stokes":
        required += ("navier-kernel-type-equivalence", "navier-corrected-lambda")
    by_gate: dict[str, list[dict]] = {}
    for row in rows:
        by_gate.setdefault(row["gate"], []).append(row)
    problems: list[str] = []
    blocked: list[str] = []
    for name in required:
        matches = by_gate.get(name, [])
        if len(matches) != 1:
            blocked.append(f"{name} missing or repeated")
        elif matches[0]["status"] == "fail":
            problems.append(f"{name}: {matches[0]['detail']}")
        elif matches[0]["status"] != "pass":
            blocked.append(name)
    for row in by_gate.get("nested-scope-parity", []):
        if row["status"] == "fail":
            problems.append(f"nested-scope-parity: {row['detail']}")
    for row in by_gate.get("plan-export", []):
        if row["status"] == "fail":
            problems.append(f"plan-export: {row['detail']}")
    wire = by_gate.get("legacy-wire-diagnostic", [])
    old_logical = sum(entry.get("logicalPresentationSha256") is not None
                      for entry in snapshot(target)["entries"])
    if len(wire) != 1:
        blocked.append("old logical-tree audit missing")
    else:
        if wire[0].get("logicalMismatchCount", old_logical) != 0 or \
                wire[0].get("logicalOldHashMatches") != old_logical:
            problems.append(f"old logical-tree hashes: "
                            f"{wire[0].get('logicalOldHashMatches', 0)}/{old_logical} exact")
    # A trace alone is insufficient if one of the promised artifacts is
    # missing or malformed. Require the actual TeX, PDF and HTML signatures.
    outputs = by_gate.get("generated-output", [])
    if len(outputs) != 4:
        blocked.append(f"generated artifacts {len(outputs)}/4")
    else:
        for row in outputs:
            if row["status"] == "fail":
                problems.append(f"generated-output: {row['detail']}")
            elif row["status"] != "pass":
                blocked.append(row["detail"])
    status = "fail" if problems else "blocked" if blocked else "pass"
    detail = ("; ".join((problems + blocked)[:12]) if problems or blocked else
              f"Captured text, {old_logical} old logical trees, exact Lean inventory, "
              "verified source spans and both renderer traces agree")
    result = issue(gate, status, detail, target)
    result["oldLogicalTreesChecked"] = old_logical
    result["limitations"] = ("Only CKN pretty mode has a full pinned old definition-body JSON; "
                             "other targets use the frozen root/field snapshot, source, "
                             "kernel and rendered-consumer evidence. Whole-entry old-wire "
                             "hashes are reported separately as diagnostics.")
    return result


def check_generated(output_root: Path) -> list[dict]:
    results: list[dict] = []
    nested_scope_count = 0
    for target in TARGETS:
        target_start = len(results)
        folder = output_root / target
        legacy = folder / "legacy.json"
        if not legacy.is_file():
            results.append(issue("legacy-export", "blocked", f"Missing {legacy}", target))
        elif not legacy.stat().st_size:
            results.append(issue("legacy-export", "fail", f"Empty {legacy}", target))
        else:
            try:
                results.extend(_compare_legacy(legacy, target))
                results.append(_compare_frozen_bodies(legacy, target))
                results.append(_compare_named_fallback(legacy, target))
                if target == "ckn-reference":
                    results.append(_compare_reference_literal(legacy))
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
                results.append(issue("legacy-visible-text", "fail",
                                     f"Malformed legacy export: {type(exc).__name__}: {exc}", target))
        if target == "navier-stokes":
            try:
                results.append(_compare_navier_type_equivalence(legacy))
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
                results.append(issue("navier-kernel-type-equivalence", "fail",
                                     f"Malformed type certificate input: {type(exc).__name__}: {exc}",
                                     target))
        plan_path = folder / "plan.json"
        if not plan_path.is_file():
            results.append(issue("plan-export", "blocked", f"Missing {plan_path}", target))
            if target == "ckn-expressions":
                results.append(_compare_ckn_inherited_view(plan_path, legacy))
            if target in ("ckn-expressions", "ckn-targets", "kdv-targets"):
                results.append(issue("parent-projection-alias", "blocked",
                                     "Plan is missing", target))
            if target == "ckn-targets":
                results.append(issue("ckn-target-unpack", "blocked", "Plan is missing", target))
            results.append(_migration_fidelity(results[target_start:], target))
            continue
        try:
            plan = read_json(plan_path)
        except (json.JSONDecodeError, UnicodeDecodeError) as exc:
            results.append(issue("plan-export", "fail", f"Invalid JSON: {exc}", target))
            if target == "ckn-expressions":
                results.append(_compare_ckn_inherited_view(plan_path, legacy))
            if target in ("ckn-expressions", "ckn-targets", "kdv-targets"):
                results.append(issue("parent-projection-alias", "fail",
                                     "Plan JSON is invalid", target))
            if target == "ckn-targets":
                results.append(issue("ckn-target-unpack", "fail", "Plan JSON is invalid", target))
            results.append(_migration_fidelity(results[target_start:], target))
            continue
        try:
            results.extend(_compare_plan(plan, target, legacy))
        except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
            results.append(issue("plan-parity", "fail", f"Malformed plan: {type(exc).__name__}: {exc}", target))
        if target in ("ckn-expressions", "ckn-targets", "kdv-targets"):
            try:
                results.append(_compare_parent_alias(plan, target))
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
                results.append(issue("parent-projection-alias", "fail",
                                     f"Malformed inherited view: {type(exc).__name__}: {exc}", target))
        if target == "ckn-targets":
            try:
                results.append(_compare_ckn_target_unpack(plan))
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
                results.append(issue("ckn-target-unpack", "fail",
                                     f"Malformed data unpack: {type(exc).__name__}: {exc}", target))
        if target == "navier-stokes":
            try:
                results.append(_compare_navier_corrected_lambda(plan, folder))
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
                results.append(issue("navier-corrected-lambda", "fail",
                                     f"Malformed corrected lambda: {type(exc).__name__}: {exc}", target))
        if target == "ckn-expressions":
            results.append(_compare_ckn_inherited_view(plan_path, legacy))
        for name in ("legacy.json", "document.tex", "document.html", "document.pdf"):
            path = folder / name
            if not path.is_file():
                results.append(issue("generated-output", "blocked", f"Missing {name}", target))
            elif path.stat().st_size == 0:
                results.append(issue("generated-output", "fail", f"Empty {name}", target))
            else:
                data = path.read_bytes()
                plausible = (name != "document.pdf" or data.startswith(b"%PDF-") and b"%%EOF" in data[-2048:])
                plausible = plausible and (name != "document.html" or b"<html" in data.lower())
                plausible = plausible and (name != "document.tex" or b"\\begin{document}" in data)
                results.append(issue("generated-output", "pass" if plausible else "fail",
                                     f"{name}: {len(data)} bytes" if plausible else
                                     f"{name} has no recognizable format signature", target))
        if legacy.is_file() and legacy.stat().st_size:
            try:
                scope_result, checked = _compare_scope_translation(legacy, plan, target)
                nested_scope_count += checked
                if scope_result is not None:
                    results.append(scope_result)
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
                results.append(issue("nested-scope-parity", "fail",
                                     f"Malformed legacy export: {type(exc).__name__}: {exc}", target))
        try:
            results.append(_compare_traces(folder, target, len(snapshot(target)["entries"])))
        except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
            results.append(issue("renderer-trace", "fail",
                                 f"Malformed renderer trace: {type(exc).__name__}: {exc}", target))
        results.append(_migration_fidelity(results[target_start:], target))
    if not nested_scope_count:
        results.append(issue("nested-scope-parity", "blocked",
                             "No generated quantified theorem, proposition definition or proof field was checked"))
    return results


def check_cli_contract() -> list[dict]:
    """Exercise the public CLI with hostile schema and literal fallback input."""
    env = os.environ.copy()
    env["PYTHONPATH"] = os.pathsep.join(filter(None, [str(ROOT / "python"), env.get("PYTHONPATH", "")]))
    liveverso = Path(os.environ.get("LEANPRINT_VERSO_PROJECT",
                                    "/home/jaume/Projects/Research/ChatGPT/LiveVerso/backend")).parent
    katex = liveverso / "node_modules/katex/dist/katex.js"
    css = liveverso / "node_modules/katex/dist/katex.min.css"
    if "KATEX_MODULE" not in env and katex.is_file():
        env["KATEX_MODULE"] = str(katex)
    if "KATEX_CSS" not in env and css.is_file():
        env["KATEX_CSS"] = str(css)
    command = [sys.executable, "-m", "leanprint", "render"]
    with tempfile.TemporaryDirectory(prefix="leanprint-acceptance-") as temporary:
        folder = Path(temporary)
        source = folder / "input.json"
        output = folder / "output.html"
        source.write_text(json.dumps({"schema": 999, "contractVersion": 1, "title": "schema probe", "blocks": [],
                                      "declarations": [], "assets": {}}), encoding="utf-8")
        bad = subprocess.run([*command, str(source), "--format", "html", "--output", str(output)],
                             cwd=ROOT, env=env, text=True, capture_output=True)
        if "No module named leanprint" in bad.stderr:
            return [issue("cli-schema", "blocked", "Python renderer CLI is not installed")]
        if bad.returncode == 0 or "schema" not in (bad.stdout + bad.stderr).lower():
            schema_result = issue("cli-schema", "fail", "Unknown schema did not yield a named diagnostic")
        else:
            schema_result = issue("cli-schema", "pass", "Unknown schema rejected with diagnostic")

        hostile = "<img src=x onerror=alert(1)> & Ω"
        fixture = {"schema": 3, "contractVersion": 1,
                   "title": "fallback probe", "assets": {"htmlMacros": {}},
                   "blocks": [{"kind": "formula", "expr": {"tex": "",
                               "leanFallback": hostile, "references": []}}],
                   "declarations": []}
        canonical = subprocess.run(
            ["node", "--input-type=module", "-e",
             "import fs from 'node:fs'; import {completeFixturePlan} from './web/test_fixtures.ts'; "
             "process.stdout.write(JSON.stringify(completeFixturePlan(JSON.parse(fs.readFileSync(0,'utf8')))));"],
            cwd=ROOT, input=json.dumps(fixture, ensure_ascii=False), text=True, capture_output=True, check=True)
        source.write_text(canonical.stdout, encoding="utf-8")
        good = subprocess.run([*command, str(source), "--format", "html", "--output", str(output)],
                              cwd=ROOT, env=env, text=True, capture_output=True)
        if good.returncode:
            message = (good.stderr or good.stdout)[-400:]
            pending = ("Missing packaged HTML renderer" in message or
                       "Cannot find module 'katex'" in message or
                       "MODULE_NOT_FOUND" in message and "katex" in message)
            fallback_result = issue("html-fallback-escaping", "blocked" if pending else "fail",
                                    f"Fallback render unavailable: {message}" if pending else
                                    f"Fallback render failed: {message}")
        elif not output.is_file():
            fallback_result = issue("html-fallback-escaping", "fail", "CLI produced no HTML")
        else:
            html = output.read_text(encoding="utf-8")
            safe = "<img" not in html and "&lt;img" in html and "&amp;" in html and "Ω" in html
            fallback_result = issue("html-fallback-escaping", "pass" if safe else "fail",
                                    "Unknown Lean text preserved and HTML escaped" if safe else
                                    "Unknown Lean text was lost or rendered as active markup")
        return [schema_result, fallback_result]


if __name__ == "__main__":
    unittest.main()
