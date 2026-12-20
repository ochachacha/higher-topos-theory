from pathlib import Path
import subprocess
import hashlib

checkout = Path(__file__).resolve().parents[2]
handoff = checkout / ".lake/2964-handoff"
archive = checkout.parent.parent / ".tools/2964-canonical-slice-verified-cache/2964-handoff"
old = archive / "cofinality"
staged = handoff / "staged"
library = staged / "lib"
base = checkout / ".lake/build/lib/lean"
book = base / "HigherToposTheory/Chapter5"
library.mkdir(parents=True, exist_ok=True)

def run(*command):
    return subprocess.run(command, cwd=checkout, check=True, text=True, capture_output=True).stdout

def mount(path, directory):
    link = directory / path.name
    link.unlink(missing_ok=True)
    link.symlink_to(path.resolve(strict=True))

def mount_module(module, source, destination):
    for suffix in [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]:
        mount(source / (module + suffix), destination)

worktrees = checkout.parent
relative = worktrees / "2967-relative-small-colimit-closure"
diagrams = worktrees / "2946-relative-small-shape-compactness"
exact_colimits = "aa5e360aadf0086de7f2d653c42f8011edb5b1d5"
exact_diagrams = "f1359dc3211468bfa69f1d4ac9fa73d3d410cdc6"
relative_lib = relative / ".lake/2967-handoff/lib/HigherToposTheory/Chapter5"
diagram_lib = diagrams / ".lake/build/lib/lean/HigherToposTheory/Chapter5"
prefix = "HigherToposTheory/Chapter5/"
for worktree, rev, module, artifacts in [
    (relative, exact_colimits, "CompactColimits", relative_lib),
    (relative, exact_colimits, "FatDiagramDiagonal", relative_lib),
    (relative, exact_colimits, "CompactLeftFibrationComparison", relative_lib),
    (diagrams, exact_diagrams, "CompactDiagramObjectsRelative", diagram_lib),
]:
    module_path = prefix + module + ".lean"
    run("git", "-C", str(worktree), "diff", "--exit-code", rev, "--", module_path)
    print(f"{rev}:{module_path} {run('git', '-C', str(worktree), 'rev-parse', f'{rev}:{module_path}').strip()}")
    assert not (checkout / module_path).exists(), module_path
    for suffix in [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]:
        assert not (book / (module + suffix)).exists() or (book / (module + suffix)).is_symlink()
    mount_module(module, artifacts, book)
    artifact = (book / f"{module}.olean").resolve(strict=True)
    print(f"  {hashlib.sha256(artifact.read_bytes()).hexdigest()}  {artifact}")

for module in ["ConstantDiagramUndercategories", "CompactGeneratorDiagramTests", "CompactGeneratorFilteredSlices"]:
    mount_module(module, old, library)

# The previous replay recorded the sandbox's old absolute worktree location.
old_path = archive / "closure-overlay/lean-path"
local_path = run("lake", "env", "printenv", "LEAN_PATH").strip()
# This read-only package cache includes the private imports needed for axiom
# traversal. Its source pin is identical to the normal Book build.
shared = checkout.parent.parent / ".tools/queue61-c12e053-verified-cache/packages/lean-formalizations"
shared_pin = "add9228c0df77a23adcc9653d123929c556bdde1"
assert run("git", "-C", str(shared), "rev-parse", "HEAD").strip() == shared_pin
shared_lib = shared / ".lake/build/lib/lean"
local_path = ":".join(
    str(shared_lib) if "/lean-formalizations/.lake/build/lib/lean" in entry else entry
    for entry in local_path.split(":")
)
print(f"Read-only staged Shared cache at {shared_pin}: {shared_lib}")
(handoff / "staged-lean-path").write_text(f"{library}:{local_path}\n")
print(f"Previous overlay path: {old_path.read_text().strip().split(':')[-2]}")
print(f"Current Book cache: {base}")
print(f"Current staged modules: {library}")

# Mount the exact presheaf and Ind inputs by dependency, using the local
# Book modules whenever the staged Book already provides them.
ind = worktrees / "2982-ind-objects-limit-characterization"
ind_handoff = ind / ".lake/2982-handoff"
ind_checkout = ind_handoff / "overlay"
ind_lib = ind_checkout / ".lake/build/lib/lean"
import re
visited = set()
def mount_ind(module):
    if module in visited or not module.startswith("HigherToposTheory."):
        return
    visited.add(module)
    path = Path(module.replace(".", "/"))
    if (checkout / path.with_suffix(".lean")).exists():
        return
    source = ind_checkout / path.with_suffix(".lean")
    if not source.is_file():
        raise FileNotFoundError(source)
    for dependency in re.findall(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", source.read_text(), re.M):
        mount_ind(dependency)
    destination = base / path.parent
    destination.mkdir(parents=True, exist_ok=True)
    for suffix in [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]:
        link = destination / (path.name + suffix)
        assert not link.exists() or link.is_symlink(), link
    mount_module(path.name, ind_lib / path.parent, destination)
    print(f"{module}: {run('git', 'hash-object', str(source)).strip()}")

for module in ("PrintedPresheafSmallSlices", "IndObjectsCharacterization"):
    mount_ind("HigherToposTheory.Chapter5." + module)
