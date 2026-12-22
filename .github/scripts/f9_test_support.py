"""Use the same F9 helper modules in standalone and integration discovery."""

from pathlib import Path
import sys


def add_f9_script_path():
    root_scripts = str(Path(__file__).resolve().parents[2] / "scripts")
    if root_scripts not in sys.path:
        sys.path.insert(0, root_scripts)
