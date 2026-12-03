"""Replay the eight certificate blocks of the Theorem C proof (see ../scripts/r3_certificates.py)."""
import runpy
from pathlib import Path
runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts" / "r3_certificates.py"))
print("all certificate blocks passed")
