import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

DESCRIPTION = (
    "Stdlib-only Lean-to-JSON matrix binding checker: parses literal Lean template and "
    "certificate definitions, verifies bit-for-bit equality with codes/*.json, and prints canonical checks_sha256."
)

CERT_SPECS: dict[str, tuple[str, str, str]] = {
    "90-10-8": ("Cert90.lean", "cert90Hx", "cert90Hz"),
    "154-22-9": ("Cert154.lean", "cert154Hx", "cert154Hz"),
    "160-8-14": ("Cert160.lean", "cert160Hx", "cert160Hz"),
    "252-36-12": ("Cert252Top1.lean", "cert252Top1Hx", "cert252Top1Hz"),
}


def canonical_checks_sha256(hx: list[list[int]], hz: list[list[int]]) -> str:
    canon = {
        "X": sorted(sorted(int(q) for q in row) for row in hx),
        "Z": sorted(sorted(int(q) for q in row) for row in hz),
    }
    blob = json.dumps(canon, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(blob.encode("ascii")).hexdigest()


def parse_signed_int(tok: str) -> int:
    s = tok.strip()
    if s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    return int(s)


def extract_block(text: str, start_pat: str, end_pat: str) -> str:
    m_start = re.search(start_pat, text)
    if not m_start:
        raise ValueError(f"missing block start: {start_pat}")
    m_end = re.search(end_pat, text[m_start.end():])
    if not m_end:
        raise ValueError(f"missing block end: {end_pat}")
    return text[m_start.end():m_start.end() + m_end.start()]


def parse_entry_rows(block: str, ctor: str, arity: int) -> list[list[tuple[int, ...]]]:
    rows: list[list[tuple[int, ...]]] = []
    int_pat = r"(?:\(-?\d+\)|-?\d+)"
    entry_re = re.compile(rf"\b{ctor}\s+" + r"\s+".join(f"({int_pat})" for _ in range(arity)))
    for raw_row in re.findall(r"\[([^\[\]]+)\]", block):
        entries = [tuple(parse_signed_int(g) for g in m.groups()) for m in entry_re.finditer(raw_row)]
        if entries:
            rows.append(entries)
    if not rows:
        raise ValueError(f"no {ctor} rows parsed")
    return rows


def parse_lean_template(path: Path, def_name: str, ctor: str, arity: int) -> dict[str, list[list[tuple[int, ...]]]]:
    text = path.read_text(encoding="utf-8")
    body = extract_block(text, rf"def\s+{re.escape(def_name)}\b", r"\n\s*\n|\nend\s+")
    x_blk = extract_block(body, r"xRows\s*:=\s*\[", r"\]\s*zRows\s*:=")
    z_blk = extract_block(body, r"zRows\s*:=\s*\[", r"\]\s*\}")
    return {
        "X": parse_entry_rows(x_blk, ctor, arity),
        "Z": parse_entry_rows(z_blk, ctor, arity),
    }


def build_bt_checks(rows: list[list[tuple[int, ...]]], p: int, coeffs: list[int]) -> list[list[int]]:
    out: list[list[int]] = []
    for row in rows:
        entries = [
            (col, sum(b * c for b, c in zip(bs, coeffs)) % p)
            for col, *bs in row
        ]
        for s in range(p):
            out.append([col * p + ((s + sh) % p) for col, sh in entries])
    return out


def build_pp_checks(rows: list[list[tuple[int, ...]]], p1: int, p2: int, coeffs: list[int]) -> list[list[int]]:
    ord_g = p1 * p2
    xs = [c // p2 for c in coeffs]
    ys = [c % p2 for c in coeffs]
    out: list[list[int]] = []
    for row in rows:
        entries: list[tuple[int, int]] = []
        for col, b0, b1, b2 in row:
            sx = (b0 * xs[0] + b1 * xs[1] + b2 * xs[2]) % p1
            sy = (b0 * ys[0] + b1 * ys[1] + b2 * ys[2]) % p2
            entries.append((col, sx * p2 + sy))
        for s in range(ord_g):
            sx_s, sy_s = s // p2, s % p2
            out.append([
                col * ord_g + (((sx_s + (sh // p2)) % p1) * p2 + ((sy_s + (sh % p2)) % p2))
                for col, sh in entries
            ])
    return out


def parse_literal_nat_matrix(text: str, def_name: str) -> list[list[int]] | None:
    m_lit = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s*\(\s*List\s+Nat\s*\)\s*:=\s*\[", text)
    if not m_lit:
        return None
    start = m_lit.end() - 1
    depth = 0
    for idx in range(start, len(text)):
        ch = text[idx]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                parsed = json.loads(text[start:idx + 1])
                return [[int(q) for q in row] for row in parsed]
    raise ValueError(f"unterminated literal matrix for {def_name}")


def eval_lean_matrix_def(lean_dir: Path, cert_file: str, def_name: str) -> list[list[int]]:
    text = (lean_dir / cert_file).read_text(encoding="utf-8")
    m_bt = re.search(
        rf"def\s+{re.escape(def_name)}\b[^\n]*?:=\s*buildBtChecks\s+(\w+)\s+(true|false)\s+([\d ]+)",
        text,
    )
    if m_bt:
        tpl_name, is_z, nums_s = m_bt.group(1), m_bt.group(2) == "true", m_bt.group(3)
        nums = [int(t) for t in nums_s.split()]
        tpl = parse_lean_template(lean_dir / "BreakthroughLift.lean", tpl_name, "e5", 6)
        return build_bt_checks(tpl["Z" if is_z else "X"], nums[0], nums[1:6])
    m_pp = re.search(
        rf"def\s+{re.escape(def_name)}\b[^\n]*?:=\s*buildLiftedChecks\s+(\w+)\s+(true|false)\s+([\d ]+)",
        text,
    )
    if m_pp:
        tpl_name, is_z, nums_s = m_pp.group(1), m_pp.group(2) == "true", m_pp.group(3)
        nums = [int(t) for t in nums_s.split()]
        tpl = parse_lean_template(lean_dir / "PairPartitionLift.lean", tpl_name, "ce", 4)
        return build_pp_checks(tpl["Z" if is_z else "X"], nums[0], nums[1], nums[2:5])
    lit = parse_literal_nat_matrix(text, def_name)
    if lit is not None:
        return lit
    raise ValueError(f"unsupported matrix definition for {def_name} in {cert_file}")


def default_codes_dir(repo_root: Path) -> Path:
    public_codes = repo_root / "codes"
    if public_codes.is_dir():
        return public_codes
    return repo_root / "certs" / "qldpc-challenge-export"


def check_one_slug(repo_root: Path, codes_dir: Path, slug: str) -> tuple[bool, str]:
    if slug not in CERT_SPECS:
        return False, f"BINDING_FAIL slug={slug} reason=unknown_slug"
    cert_file, hx_def, hz_def = CERT_SPECS[slug]
    lean_dir = repo_root / "campaigns" / "qldpc-w6" / "lean" / "CampaignQldpcW6"
    code_path = codes_dir / f"{slug}.json"
    if not code_path.is_file():
        return False, f"BINDING_FAIL slug={slug} reason=missing_json path={code_path}"
    lean_hx = eval_lean_matrix_def(lean_dir, cert_file, hx_def)
    lean_hz = eval_lean_matrix_def(lean_dir, cert_file, hz_def)
    doc = json.loads(code_path.read_text(encoding="utf-8"))
    json_hx = [[int(q) for q in r] for r in doc["checks"]["X"]]
    json_hz = [[int(q) for q in r] for r in doc["checks"]["Z"]]
    lean_hx_canon = sorted(sorted(r) for r in lean_hx)
    lean_hz_canon = sorted(sorted(r) for r in lean_hz)
    json_hx_canon = sorted(sorted(r) for r in json_hx)
    json_hz_canon = sorted(sorted(r) for r in json_hz)
    lean_sha = canonical_checks_sha256(lean_hx, lean_hz)
    json_sha = canonical_checks_sha256(json_hx, json_hz)
    if lean_hx_canon != json_hx_canon or lean_hz_canon != json_hz_canon or lean_sha != json_sha:
        return False, f"BINDING_FAIL slug={slug} lean_sha={lean_sha} json_sha={json_sha}"
    return True, f"BINDING_OK slug={slug} rows_x={len(lean_hx)} rows_z={len(lean_hz)} checks_sha256={lean_sha}"


def main(argv: list[str] | None = None) -> int:
    repo_root = Path(__file__).resolve().parents[1]
    ap = argparse.ArgumentParser(description=DESCRIPTION)
    ap.add_argument("--slug", action="append", default=None, help="Code slug(s) to check (default: all formal certs)")
    ap.add_argument("--codes-dir", type=Path, default=None, help="Directory holding <slug>.json files")
    args = ap.parse_args(argv)
    codes_dir = args.codes_dir if args.codes_dir is not None else default_codes_dir(repo_root)
    slugs = args.slug if args.slug else list(CERT_SPECS.keys())
    for slug in slugs:
        ok, msg = check_one_slug(repo_root, codes_dir, slug)
        print(msg, file=sys.stdout if ok else sys.stderr)
        if not ok:
            return 1
    print(f"BINDING_ALL_OK count={len(slugs)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
