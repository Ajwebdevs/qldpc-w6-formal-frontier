import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

DESCRIPTION = (
    "Independent Lean 4 kernel replay runner: stages only accepted project .olean artifacts "
    "into a clean temporary directory and replays leaf or targeted modules through leanchecker -v."
)

ELAN_BIN = Path.home() / ".elan" / "bin"


def resolve_tool(name: str) -> str:
    candidate = ELAN_BIN / name
    if candidate.is_file():
        return str(candidate)
    found = shutil.which(name)
    if found:
        return found
    raise FileNotFoundError(f"required Lean binary not found: {name}")


def collect_project_oleans(build_lib_dir: Path, namespaces: list[str]) -> list[Path]:
    collected: list[Path] = []
    seen: set[Path] = set()
    for ns in namespaces:
        root_olean = build_lib_dir / f"{ns}.olean"
        if root_olean.is_file() and root_olean not in seen:
            seen.add(root_olean)
            collected.append(root_olean)
        ns_dir = build_lib_dir / ns
        if ns_dir.is_dir():
            for path in sorted(ns_dir.rglob("*.olean")):
                if path not in seen:
                    seen.add(path)
                    collected.append(path)
    return collected


def olean_to_module_name(build_lib_dir: Path, olean: Path) -> str:
    return ".".join(olean.relative_to(build_lib_dir).with_suffix("").parts)


def select_replay_targets(build_lib_dir: Path, oleans: list[Path]) -> list[str]:
    names = [olean_to_module_name(build_lib_dir, o) for o in oleans]
    prefixes = {n.rsplit(".", 1)[0] for n in names if "." in n}
    return [n for n in names if n not in prefixes]


def run_single_replay(args: tuple[str, str, str]) -> tuple[str, int, float, str, str]:
    leanchecker_bin, lean_path, mod = args
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_path
    t0 = time.monotonic()
    proc = subprocess.run(
        [leanchecker_bin, "-v", mod], env=env, capture_output=True, text=True
    )
    return mod, proc.returncode, time.monotonic() - t0, proc.stdout.strip(), proc.stderr.strip()


def replay_namespaces(
    repo_root: Path,
    namespaces: list[str],
    modules: list[str] | None = None,
    workers: int = 1,
) -> int:
    lean_bin = resolve_tool("lean")
    leanchecker_bin = resolve_tool("leanchecker")
    build_lib_dir = repo_root / ".lake" / "build" / "lib" / "lean"
    if not build_lib_dir.is_dir():
        build_lib_dir = repo_root / ".lake" / "build" / "lib"
    stage_ns = list(namespaces)
    if modules:
        for mod in modules:
            top = mod.split(".", 1)[0]
            if top not in stage_ns:
                stage_ns.append(top)
        if "FoundryCore" not in stage_ns:
            stage_ns.append("FoundryCore")
    oleans = collect_project_oleans(build_lib_dir, stage_ns)
    if not oleans:
        print(f"REPLAY_ERROR: no .olean files found under {build_lib_dir}")
        return 1
    available = {olean_to_module_name(build_lib_dir, o) for o in oleans}
    if modules:
        missing = [m for m in modules if m not in available]
        if missing:
            print(f"REPLAY_ERROR: missing .olean for requested modules: {missing}", file=sys.stderr)
            return 1
        targets = list(modules)
    else:
        targets = select_replay_targets(build_lib_dir, oleans)
    sysroot_proc = subprocess.run(
        [lean_bin, "--print-libdir"], check=True, capture_output=True, text=True
    )
    sys_libdir = sysroot_proc.stdout.strip()
    with tempfile.TemporaryDirectory(prefix="lean-replay-") as tmp:
        stage = Path(tmp)
        for olean in oleans:
            rel = olean.relative_to(build_lib_dir)
            dest = stage / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(olean, dest)
        lean_path = f"{stage}{os.pathsep}{sys_libdir}"
        t_all = time.monotonic()
        jobs = [(leanchecker_bin, lean_path, mod) for mod in targets]
        n_workers = max(1, min(workers, len(jobs)))
        if n_workers == 1:
            results = [run_single_replay(job) for job in jobs]
        else:
            results = []
            with ProcessPoolExecutor(max_workers=n_workers) as pool:
                futs = [pool.submit(run_single_replay, job) for job in jobs]
                for fut in as_completed(futs):
                    results.append(fut.result())
            order = {m: idx for idx, m in enumerate(targets)}
            results.sort(key=lambda item: order[item[0]])
        for mod, rc, dt, out, err in results:
            if rc != 0:
                if out:
                    print(out)
                if err:
                    print(err, file=sys.stderr)
                print(f"REPLAY_FAIL module={mod} exit={rc}", file=sys.stderr)
                return rc
            print(f"REPLAY_OK module={mod} sec={dt:.2f}")
        print(f"REPLAY_ALL_OK modules={len(targets)} workers={n_workers} sec={time.monotonic() - t_all:.2f}")
        return 0


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description=DESCRIPTION)
    ap.add_argument("namespaces", nargs="*", help="Root Lean namespaces to stage and replay")
    ap.add_argument("--modules", nargs="+", default=None, help="Specific Lean module names to replay")
    ap.add_argument("--workers", type=int, default=1, help="Parallel leanchecker worker processes")
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    repo_root = Path(__file__).resolve().parents[1]
    namespaces = args.namespaces if args.namespaces else ["FoundryCore", "CampaignQldpcW6"]
    return replay_namespaces(repo_root, namespaces, modules=args.modules, workers=args.workers)


if __name__ == "__main__":
    raise SystemExit(main())
