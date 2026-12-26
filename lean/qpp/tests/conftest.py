import sys
from pathlib import Path

# The package qpp is imported from lean/, its root, whichever way pytest was started (python3 -m pytest puts the
# current folder on the path, pytest alone does not) and whichever inifile it chose.
_ROOT = str(Path(__file__).resolve().parents[2])
if _ROOT in sys.path:
    sys.path.remove(_ROOT)
sys.path.insert(0, _ROOT)
