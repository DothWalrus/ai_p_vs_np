"""Build registered Lean modules, recompile their sources, and audit printed axioms.

Only project modules reachable from formalization/PvsNpCertificates.lean are
registered. Each must contain explicit #print axioms declarations. This checks
those declarations and their dependencies; it does not identify a theorem with
research prose or audit every unused declaration in a source file.
"""
import argparse
from pathlib import Path
import re
import subprocess

from check_axiom_report import check


ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formalization"
IMPORT = re.compile(r"^(?:public )?import (PvsNpCertificates(?:\.[A-Za-z0-9_]+)*)$", re.M)
PRINT = re.compile(r"^#print axioms ([A-Za-z0-9_.']+)$", re.M)
NAMESPACE = re.compile(r"^namespace ([A-Za-z0-9_.]+)$", re.M)


ANY_PROJECT_IMPORT = re.compile(r"^.*\bimport\b.*PvsNpCertificates.*$", re.M)


def registered_sources():
    seen = set()
    ordered = []

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        source = FORMAL.joinpath(*module.split('.')).with_suffix('.lean')
        content = source.read_text(encoding="utf-8")
        for line in ANY_PROJECT_IMPORT.findall(content):
            if not IMPORT.fullmatch(line):
                raise RuntimeError(f"Unrecognized project import in {source.name}: {line}")
        for dependency in IMPORT.findall(content):
            visit(dependency)
        if module != "PvsNpCertificates":
            ordered.append((source, content))

    visit("PvsNpCertificates")
    registered = {source for source, _ in ordered}
    stray = sorted(path.name for path in (FORMAL / "PvsNpCertificates").rglob("*.lean")
                   if path not in registered)
    if stray:
        raise RuntimeError("Lean sources not registered from the root import file: "
                           + ", ".join(stray))
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--no-build', action='store_true',
                        help='Reuse an already completed project build.')
    parser.add_argument('--only', metavar='MODULE',
                        help='Run Lean only for this registered module (file '
                             'stem). The textual checks still cover every '
                             'registered module. Totals quoted in documents '
                             'must come from a full run.')
    args = parser.parse_args()
    wrapper = ROOT / "formalization" / "lakew"
    if not args.no_build:
        subprocess.run([str(wrapper), "build"], cwd=ROOT, check=True)
    count = 0
    for source, content in registered_sources():
        namespaces = NAMESPACE.findall(content)
        # Nested helper namespaces are allowed below the first one; printed
        # declarations are qualified by the first and must be reported by Lean.
        if not namespaces or any(not (name == namespaces[0]
                                      or '.' not in name) for name in namespaces):
            raise RuntimeError(f"Unexpected namespace layout in {source.name}")
        # Reject tokens that could hide a hole from the compiler output. This
        # also rejects them inside comments; reword the comment in that case.
        forbidden = re.findall(r"\b(?:sorry|admit|set_option|native_decide)\b", content)
        if forbidden:
            raise RuntimeError(f"Forbidden token {forbidden[0]!r} in {source.name}")
        declarations = PRINT.findall(content)
        if not declarations:
            raise RuntimeError(f"No explicit axiom checks in {source.name}")
        relative = source.relative_to(FORMAL)
        if args.only and source.stem != args.only:
            continue
        result = subprocess.run([str(wrapper), "env", "lean", str(relative)],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=False)
        report = FORMAL / "evidence" / ("replay-" + source.stem + ".txt")
        report.write_text(result.stdout, encoding="utf-8")
        if result.returncode:
            raise RuntimeError(f"Lean failed for {relative}; see {report.relative_to(ROOT)}")
        # A hole in a declaration without a printed axiom line still warns.
        if re.search(r": warning:|declaration uses", result.stdout):
            raise RuntimeError(f"Warnings or holes in {relative}; see {report.relative_to(ROOT)}")
        for declaration in declarations:
            qualified = (declaration if declaration.startswith(namespaces[0] + '.')
                         else namespaces[0] + '.' + declaration)
            check(result.stdout, qualified)
            count += 1
        print(f"PASS: {relative}: {len(declarations)} explicit axiom checks")
    if args.only:
        if not count:
            raise RuntimeError(f"Module {args.only!r} is not registered")
        print(f"PASS: {count} declarations of {args.only} rebuilt and audited "
              "(single-module replay)")
        return
    print(f"PASS: {count} declarations rebuilt and audited with pinned dependencies")


if __name__ == '__main__':
    main()
