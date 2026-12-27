"""Replay the symbolic and numerical controls from a fresh scratch directory."""
import sys
import os
import hashlib
import difflib
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import copyfile

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, PYTHONUTF8="1", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
           MKL_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
CASES = [
    ("capture/check_capture.py", "capture/check_capture.log"),
    ("comparison/check_disks.py", "comparison/checks.log"),
    ("stress/enclose.py", "stress/polygon.csv"),
    ("stress/checks.py", "stress/checks.txt"),
    ("stress/orbits.py", "stress/orbits.csv"),
    ("stress/optimal.py", "stress/optimal.csv"),
    ("stress/support.py", "stress/support.csv"),
    ("stress/conditioning.py", "stress/conditioning.csv"),
    ("stress/geometry.py", "stress/geometry.txt"),
]


def main():
    if not __debug__:
        raise SystemExit("Please run with assertions enabled")
    print(sys.version, flush=True)
    with TemporaryDirectory(prefix="kerr-numerics-") as folder:
        stage = Path(folder)
        for file, _ in CASES:
            copyfile(ROOT / file, stage / Path(file).name)
        for file, ref in CASES:
            print('Checking', file, flush=True)
            proc = run([sys.executable, "-B", Path(file).name], cwd=stage,
                       stdout=-1, env=ENV, check=True, text=True, encoding="utf-8")
            result = proc.stdout.strip()
            expected = (ROOT / ref).read_text(encoding="utf-8-sig").strip()
            # SymPy checks report their runtime in a single informational line.
            if ref.endswith('.log'):
                print(result.splitlines()[0])
                result = result.partition('\n')[2]
                expected = expected.partition('\n')[2]
            if result != expected:
                delta = list(difflib.unified_diff(expected.splitlines(),result.splitlines(), n=1))
                raise SystemExit("Snapshot mismatch in " + ref + "\n" + "\n".join(delta[:12]))
            if ref.endswith('polygon.csv'):
                (stage / "polygon.csv").write_text(proc.stdout, encoding="utf-8")
            print('OK', ref, len(result.splitlines()), 'lines',
                  hashlib.sha256(result.encode()).hexdigest(), flush=True)
    print("All nine comparisons passed.")


if __name__ == '__main__':
    main()
