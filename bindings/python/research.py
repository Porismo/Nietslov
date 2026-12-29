"""Compatibility bindings for the installed experiment interface."""

import json
from pathlib import Path

from . import _native


def _invoke(operation, **kwargs):
    given = {k: v for k, v in kwargs.items() if v is not None}
    try:
        return json.loads(_native.invoke(operation, json.dumps(given)))
    except ValueError as exc:
        raise RuntimeError(str(exc)) from exc


def list_experiments():
    return _invoke("list")


def run_experiment(name, output=None):
    if output is not None and Path(output).exists():
        raise FileExistsError(output)
    return _invoke("run", name=name, output=None if output is None else str(output))
