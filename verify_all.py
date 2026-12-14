#!/usr/bin/env python3
"""Standalone zero-dependency verifier for all 23 Project Aletheia edit-distance codebooks.

Checks every file in codes/ using exact full 2D Wagner-Fischer Levenshtein distance
(unit-cost insertion, deletion, and substitution; no pruning or symmetry shortcuts),
validates headers, alphabet, length rules, uniqueness, and pinned SHA-256 digests.

Usage:
    python3 verify_all.py
"""
import hashlib
import re
import sys
from pathlib import Path

EXPECTED = [
    ("edit2_n12_d4_size56.txt", 'fixed', 2, 12, 4, 56, "sha256:5adffd4702d78c75cc2df759568520ea5cdf7fcfd9a0e5e44b856304d6592658"),
    ("edit2_n16_d5_size80.txt", 'fixed', 2, 16, 5, 80, "sha256:d44a23f531606755292828ba5cd6b96f47c2128ac5caa18bcd8caf7d49edac73"),
    ("editvar2_n12_d4_size68.txt", 'variable', 2, 12, 4, 68, "sha256:53500e7ff0ecf8b6480e67cc7b53bb1a29f63b56df6a28576db8052adce8ea01"),
    ("editvar2_n12_d5_size21.txt", 'variable', 2, 12, 5, 21, "sha256:e95fcb914c9161c53d625793c1c0d60bc15a9f80e157452504fde994332e0535"),
    ("edit3_n8_d4_size51.txt", 'fixed', 3, 8, 4, 51, "sha256:4990c34593a76cac6a079990f3870155b0f1696c4b6329167186fab53ee9e354"),
    ("edit3_n9_d4_size105.txt", 'fixed', 3, 9, 4, 105, "sha256:50e1311bab3872dc277d5c65d6ba42f283c6a9a7eaf7f073b8b99a125655ada4"),
    ("edit3_n9_d5_size27.txt", 'fixed', 3, 9, 5, 27, "sha256:df56be4c2261b40e9610fff917428008b1a4bc83cb2d4189e57b6321a1d98d27"),
    ("edit3_n10_d4_size231.txt", 'fixed', 3, 10, 4, 231, "sha256:0ebb578eb77074a4b4ce7ab51a951a128faa1a75d375ed1241d8fe60853630fe"),
    ("editvar3_n7_d4_size25.txt", 'variable', 3, 7, 4, 25, "sha256:05b163825814bc8f6f483cc8b2246b2f0bb9b001956c7bb498ee869fef468f22"),
    ("editvar3_n8_d4_size55.txt", 'variable', 3, 8, 4, 55, "sha256:9c446ed1b5569d25a294009f3df48fc4e18fae8f2902aa379d2139d6e9315beb"),
    ("editvar3_n9_d4_size111.txt", 'variable', 3, 9, 4, 111, "sha256:763d2484e3cf716bf45351fe3beb1605a8eb8bf2a78ddaf2ed4c66eabbab098e"),
    ("editvar3_n9_d5_size29.txt", 'variable', 3, 9, 5, 29, "sha256:63d59f134b358f3f39e874ebf3a9a48e8282ce9552c85a71795fb40d7e540dc8"),
    ("editvar3_n10_d4_size245.txt", 'variable', 3, 10, 4, 245, "sha256:349b265f61990a70ac117bc6ec20420e1524efe5e7d53cb82691bc068a8e9c14"),
    ("edit4_n9_d5_size112.txt", 'fixed', 4, 9, 5, 112, "sha256:8b7ee77983fdf914405733e9ffbab28bc35b2218b65713ca901202f86a6c9e63"),
    ("edit4_n10_d5_size268.txt", 'fixed', 4, 10, 5, 268, "sha256:70d28cf19ba434c14ec311346eb60d0f1dda1e393f70ec72d4e6b6247e1139f1"),
    ("edit4_n11_d6_size148.txt", 'fixed', 4, 11, 6, 148, "sha256:a09cf9910e54d6f408a04b8c3ac033d0fe31ffbdd19fbe93b2ba99d7a70daa00"),
    ("edit4_n12_d7_size88.txt", 'fixed', 4, 12, 7, 88, "sha256:e8f6b5deffa2c40bb22e0dffe8de8b12f40563af925f09f4bc07e20e952e1a1e"),
    ("edit4_n12_d8_size32.txt", 'fixed', 4, 12, 8, 32, "sha256:d8913bcb27213ff5163dec189417d246008ddf84ed4e6e876a2e933849d46084"),
    ("edit4_n13_d8_size64.txt", 'fixed', 4, 13, 8, 64, "sha256:1cfcc659ff32920e9aaecc8fc636287b5344763bd163ccf1b0c026d465047fc0"),
    ("edit4_n13_d9_size22.txt", 'fixed', 4, 13, 9, 22, "sha256:53bc1224240e90af75a60fa61e5a8f8d0e613b313d3cb6c2e3724a175664cc75"),
    ("edit4_n14_d9_size40.txt", 'fixed', 4, 14, 9, 40, "sha256:e9f1bf1c2fd0e5312825071cbf2fafe06d25a8a7a192a1fe76c762d440c35cc0"),
    ("edit4_n15_d9_size76.txt", 'fixed', 4, 15, 9, 76, "sha256:5e842a11652e1af941fcdf330360ae15d1a96d78089e53cc5bc83f818589ad9b"),
    ("edit4_n16_d11_size24.txt", 'fixed', 4, 16, 11, 24, "sha256:c0facdd8ef13192947d94d9f69631ec5a43446ab96f1f8abfb389b3bfec0d837"),
]


def levenshtein_2d(a: str, b: str) -> int:
    """Exact full 2D Wagner-Fischer unit-cost Levenshtein distance."""
    m, n = len(a), len(b)
    dp = [[0] * (n + 1) for _ in range(m + 1)]
    for i in range(m + 1):
        dp[i][0] = i
    for j in range(n + 1):
        dp[0][j] = j
    for i in range(1, m + 1):
        ai = a[i - 1]
        row = dp[i]
        prev = dp[i - 1]
        for j in range(1, n + 1):
            cost = 0 if ai == b[j - 1] else 1
            row[j] = min(prev[j] + 1, row[j - 1] + 1, prev[j - 1] + cost)
    return dp[m][n]


def run_selftest() -> None:
    """Verify known unit-cost Levenshtein identities before checking codebooks."""
    cases = [
        ("", "", 0),
        ("0101", "0101", 0),
        ("0101", "1010", 2),   # Hamming distance 4, Levenshtein distance 2
        ("1010", "0101", 2),
        ("00000000000", "11100000000", 3),
        ("0123", "1230", 2),
        ("", "0123", 4),
    ]
    for a, b, exp in cases:
        got = levenshtein_2d(a, b)
        if got != exp:
            sys.exit(f"SELFTEST FAIL: lev({a!r}, {b!r}) = {got} != {exp}")


def parse_header(text: str):
    vals = {}
    for line in text.splitlines():
        s = line.strip()
        if not s.startswith("#"):
            continue
        for field in re.split(r"[,;]", s[1:]):
            m = re.fullmatch(r"\s*([ndq])\s*=\s*(\d+)\s*", field)
            if m:
                k, v = m.group(1), int(m.group(2))
                if vals.get(k, v) != v:
                    sys.exit(f"FAIL: conflicting header key {k}")
                vals[k] = v
    for k in "ndq":
        if k not in vals:
            sys.exit(f"FAIL: missing header key {k}")
    m = re.search(r"sha256\(codewords\)\s*=\s*([0-9a-f]{64})", text)
    variable = re.search(r"^#\s*family\s*=\s*variable\s*$", text, re.M) is not None
    return vals["n"], vals["d"], vals["q"], (m.group(1) if m else None), variable


def verify_codebook(path: Path, exp_family: str, exp_q: int, exp_n: int, exp_d: int, exp_size: int, exp_sha: str):
    text = path.read_text(encoding="ascii")
    n, d, q, claimed_sha, is_var = parse_header(text)
    family = "variable" if is_var else "fixed"
    if (family, q, n, d) != (exp_family, exp_q, exp_n, exp_d):
        sys.exit(f"FAIL {path.name}: header {(family, q, n, d)} != expected {(exp_family, exp_q, exp_n, exp_d)}")

    words = [l.strip() for l in text.splitlines() if l.strip() and not l.strip().startswith("#")]
    if len(words) != exp_size:
        sys.exit(f"FAIL {path.name}: word count {len(words)} != {exp_size}")
    if len(set(words)) != exp_size:
        sys.exit(f"FAIL {path.name}: duplicate codeword detected")

    sym = set("0123456789"[:q])
    max_seen = 0
    for w in words:
        if is_var and w == "-":
            continue
        if is_var:
            if not (1 <= len(w) <= n) or (set(w) - sym):
                sys.exit(f"FAIL {path.name}: invalid variable codeword {w!r}")
            max_seen = max(max_seen, len(w))
        else:
            if len(w) != n or (set(w) - sym):
                sys.exit(f"FAIL {path.name}: invalid fixed codeword {w!r}")
            max_seen = n
    if max_seen != n:
        sys.exit(f"FAIL {path.name}: max observed word length {max_seen} != {n}")

    digest = hashlib.sha256("".join(w + "\n" for w in sorted(words)).encode("ascii")).hexdigest()
    if claimed_sha is not None and claimed_sha != digest:
        sys.exit(f"FAIL {path.name}: header sha256 {claimed_sha} != computed {digest}")
    if digest != exp_sha.removeprefix("sha256:"):
        sys.exit(f"FAIL {path.name}: computed sha256 {digest} != manifest {exp_sha}")

    plain = ["" if w == "-" else w for w in words]
    min_dist = 10**9
    pairs = 0
    for i in range(exp_size):
        a = plain[i]
        for j in range(i + 1, exp_size):
            dist = levenshtein_2d(a, plain[j])
            pairs += 1
            if dist < d:
                sys.exit(f"FAIL {path.name}: pair ({words[i]!r}, {words[j]!r}) has distance {dist} < {d}")
            if dist < min_dist:
                min_dist = dist

    expected_pairs = exp_size * (exp_size - 1) // 2
    if pairs != expected_pairs:
        sys.exit(f"FAIL {path.name}: checked {pairs} pairs != {expected_pairs}")
    if min_dist != d:
        sys.exit(f"FAIL {path.name}: min_dist {min_dist} != {d}")
    return pairs, min_dist, digest


def main() -> None:
    run_selftest()
    codes_dir = Path(__file__).resolve().parent / "codes"
    actual_files = sorted(p.name for p in codes_dir.glob("*.txt"))
    expected_files = sorted(row[0] for row in EXPECTED)
    if actual_files != expected_files:
        sys.exit(f"FAIL: codes/ file list mismatch. Expected {len(expected_files)}, found {len(actual_files)}")

    passed = 0
    total_words = 0
    total_pairs = 0
    for idx, (fname, family, q, n, d, size, exp_sha) in enumerate(EXPECTED, start=1):
        pairs, min_d, digest = verify_codebook(codes_dir / fname, family, q, n, d, size, exp_sha)
        passed += 1
        total_words += size
        total_pairs += pairs
        tag = "var" if family == "variable" else "fix"
        print(f"[{idx:02d}/{len(EXPECTED)}] PASS  {fname:34s}  {tag} q={q} n={n:2d} d={d:2d} size={size:3d} pairs={pairs:5d} min_d={min_d:2d} sha256={digest[:16]}...")

    print(f"\nSUMMARY: {passed}/{len(EXPECTED)} PASS | {total_words:,} codewords | {total_pairs:,} unordered pairs verified | 0 violations")


if __name__ == "__main__":
    main()
