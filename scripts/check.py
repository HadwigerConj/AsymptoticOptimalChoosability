"""Check a distribution with Python 3. Use bash verify.sh to replay the proofs."""

import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def data(name):
    return json.loads(read(name))


def digest(content):
    return hashlib.sha256(content).hexdigest()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-tex", type=Path, help="compare the original main.tex if available")
    args = parser.parse_args()
    files = data("SOURCE-MANIFEST.json")["files"]
    for name, expected in files.items():
        path = ROOT / name
        require(path.is_file() and not path.is_symlink(), f"Missing or linked file {name}")
        require(digest(path.read_bytes()) == expected, f"Changed file {name}")

    pub = data("PUBLICATION.json")
    lean = data("LEAN-SOURCE-MANIFEST.json")
    status = data("VERIFICATION-STATUS.json")
    paper = data("MANUSCRIPT-CORRESPONDENCE.json")
    require(pub["pdf_sha256"] == paper["publication_pdf_sha256"] == files["main.pdf"],
            "PDF fingerprint mismatch")
    require(pub["manuscript_sha256"] == paper["publication_manuscript_sha256"],
            "Manuscript fingerprint mismatch")
    require(pub["authors"] == data("PROVENANCE.json")["authors"], "Author mismatch")
    if args.check_tex:
        require(digest(args.check_tex.read_bytes()) == pub["manuscript_sha256"],
                "Different manuscript source")
    require(pub["input_lean_source_manifest_sha256"] == status["source_manifest_sha256"]
            == files["LEAN-SOURCE-MANIFEST.json"], "Lean manifest fingerprint mismatch")
    for cohort in ("files", "build_inputs"):
        for name, sha in lean[cohort].items():
            require(files.get(name) == sha, f"Lean input mismatch for {name}")
    require(read("lean-toolchain").strip() == status["lean_toolchain"], "Toolchain mismatch")
    mathlib = [p["rev"] for p in data("lake-manifest.json")["packages"] if p["name"] == "mathlib"]
    require(mathlib == [status["mathlib_revision"]], "Mathlib revision mismatch")

    log = b""
    for step in ("build", "audit", "replay"):
        entry = status["recorded_output"][step]
        require(files[entry["file"]] == entry["sha256"], f"Different {step} record")
        log += (ROOT / entry["file"]).read_bytes()
    require(digest(log) == status["combined_output_sha256"], "Combined verification log mismatch")
    require(status["exit_code"] == 0 and b"Build completed successfully" in log, "Build incomplete")
    count = status["theorem_declarations_including_generated"]
    require(f"Axiom audit passed for {count} theorem declarations".encode() in log, "Audit incomplete")
    sources = {f[:-5].replace("/", ".") for f in lean["files"] if f != "Audit.lean"}
    replay = re.findall(r"^replaying (\S+)$", read("verification/replay.txt"), re.M)
    require(len(replay) == len(sources) == status["modules_replayed"] and set(replay) == sources,
            "Replay does not match the set of Lean modules")

    rows = re.findall(r"^\| (\d+) \| \x60([^|\x60]+)\x60 \| \*\*Proved\*\* \|",
                      read("docs/RESULTS.md"), re.M)
    results = paper["results"]
    require([r["number"] for r in results] == list(range(1, 32)), "Missing result number")
    require(rows == [(str(r["number"]), r["label"]) for r in results], "Result index mismatch")
    checks = read("verification/index.txt").splitlines()
    require(len(checks) == len(results), "Missing declaration checks")
    allowed = set(status["permitted_axioms"])
    for result, line in zip(results, checks):
        name = result["first_declaration"]
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        require(match and match[1] == name and set(match[2].split(", ")) <= allowed,
                f"Check the recorded axioms for {name}")
        require(all(f in lean["files"] for f in result["files"]), f"Missing source for {name}")
    for theorem in status["main_theorems"]:
        n = theorem["number"]
        require(theorem["declaration"] == results[n-1]["first_declaration"]
                and checks[n-1] in read("verification/audit.txt"), f"Check Theorem {n}")

    explicit = status["explicit_error"]
    require(explicit == paper["explicit_error"] and explicit["equation"] == "17.6"
            and explicit["declaration"] == "AHC.explicit_colour"
            and explicit["list_declaration"] == "AHC.explicitError"
            and explicit["file"] in lean["files"], "Missing proof of equation (17.6)")
    for name in (explicit["declaration"], explicit["list_declaration"]):
        match = re.search(r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]$",
                          read("verification/audit.txt"), re.M)
        require(match and set(match[1].split(", ")) <= allowed,
                f"Check the recorded axioms for {name}")

    print(f"Matched {len(files)} files and {len(results)} numbered results, plus equation (17.6).")
    print(f"Verified the recorded audit of {count} theorem declarations and replay of {len(replay)} modules.")


if __name__ == "__main__":
    main()
