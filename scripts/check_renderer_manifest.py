#!/usr/bin/env python3
"""Fail closed unless the pinned Palomar renderer accepts both full manifests."""
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

RENDERER = '351a8fde2398f75215fc3e4ada37061d0ef4f151'
VERSO = '304b8561790c50222551c937ce02928df0d5b445'

def git(path, *args):
    return subprocess.check_output(['git', '-C', str(path), *args], text=True).strip()

def checked_tree(path, expected=None):
    path = path.resolve(strict=True)
    root = Path(git(path, 'rev-parse', '--show-toplevel')).resolve()
    if root != path or git(path, 'status', '--porcelain', '--untracked-files=all'):
        raise RuntimeError(f'not a clean repository root: {path}')
    commit = git(path, 'rev-parse', 'HEAD')
    if expected is not None and commit != expected:
        raise RuntimeError(f'unexpected commit at {path}: {commit}')
    return commit

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--source', required=True, type=Path)
    p.add_argument('--renderer', required=True, type=Path)
    p.add_argument('--verso', required=True, type=Path)
    p.add_argument('--source-commit', required=True)
    p.add_argument('--receipt', required=True, type=Path)
    a = p.parse_args()
    receipt_path = a.receipt.resolve()
    for tree in (a.source, a.renderer, a.verso):
        if receipt_path.is_relative_to(tree.resolve()):
            raise RuntimeError('receipt must be outside input repositories')
    receipt_path.unlink(missing_ok=True)
    source_commit = checked_tree(a.source, a.source_commit)
    renderer_commit = checked_tree(a.renderer, RENDERER)
    verso_commit = checked_tree(a.verso, VERSO)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(a.renderer.resolve()))
    from scripts.render_challenge import merge_renderer_manifest, toolchain_verso_commit
    toolchain = (a.source / 'lean-toolchain').read_text().strip()
    resolved_verso = toolchain_verso_commit(toolchain)
    if resolved_verso != verso_commit:
        raise RuntimeError(f'renderer resolves Verso {resolved_verso}, checkout is {verso_commit}')
    src_manifest = a.source / 'lake-manifest.json'
    verso_manifest = a.verso / 'lake-manifest.json'
    merged = merge_renderer_manifest(json.loads(src_manifest.read_text()),
        json.loads(verso_manifest.read_text()), verso_commit,
        source_project=a.source.resolve(), source_repository=a.source.resolve())
    receipt = {'status': 'pass', 'source_commit': source_commit,
        'renderer_commit': renderer_commit, 'verso_commit': verso_commit,
        'lean_toolchain': toolchain, 'source_manifest_sha256': digest(src_manifest),
        'verso_manifest_sha256': digest(verso_manifest),
        'challenge_sha256': digest(a.source / 'Challenge.lean'),
        'merged_package_count': len(merged['packages'])}
    a.receipt.parent.mkdir(parents=True, exist_ok=True)
    a.receipt.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))

if __name__ == '__main__':
    try:
        main()
    except Exception as exc:
        print(f'renderer manifest guard failed: {exc}', file=sys.stderr)
        sys.exit(1)
