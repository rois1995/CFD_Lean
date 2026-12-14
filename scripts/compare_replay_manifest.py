"""Check an archived replay's dependency manifest against the active predecessor."""

from pathlib import Path
import sys

from verify import certificate_source


if __name__ == "__main__":
    baseline = Path(sys.argv[1])
    if baseline.read_bytes() != certificate_source("lake-manifest.json"):
        raise SystemExit(f"{baseline}: replay dependency manifest differs from the verified predecessor")
