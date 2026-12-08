#!/usr/bin/env python3
"""Differential fuzzer: streams adversarial & random test cases through BOTH
the kernel-verified Lean 4 executable oracle (`proofs/.lake/build/bin/secp521r1_spec`)
and the compiled C shared library (`build/libsecp521r1.dylib` / `.so`),
asserting bit-for-bit identical outputs across ALL 7 modules of libsecp521r1.
"""

import ctypes
import hashlib
import os
import platform
import random
import subprocess

P = (1 << 521) - 1
N = 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

SECP521R1_CONTEXT_SIGN = (1 << 0) | (1 << 9)
SECP521R1_CONTEXT_VERIFY = (1 << 0) | (1 << 8)
SECP521R1_EC_COMPRESSED = (1 << 1) | (1 << 8)
SECP521R1_EC_UNCOMPRESSED = (1 << 1)


def tagged_sha512(tag: bytes, msg: bytes) -> bytes:
    th = hashlib.sha512(tag).digest()
    return hashlib.sha512(th + th + msg).digest()


class LeanOracle:
    def __init__(self, bin_path: str):
        self.proc = subprocess.Popen(
            [bin_path],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
            bufsize=1,
        )

    def query(self, cmd: str) -> str:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(cmd + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            raise RuntimeError(f"Lean oracle terminated unexpectedly on: {cmd}")
        return line.strip()

    def close(self):
        if self.proc.stdin:
            self.proc.stdin.close()
        self.proc.wait()


class Bip32Xprv(ctypes.Structure):
    _fields_ = [
        ("key", ctypes.c_ubyte * 66),
        ("chain_code", ctypes.c_ubyte * 64),
        ("depth", ctypes.c_uint8),
        ("parent_fp", ctypes.c_ubyte * 4),
        ("child_num", ctypes.c_uint32),
    ]


class Bip32Xpub(ctypes.Structure):
    _fields_ = [
        ("pubkey", ctypes.c_ubyte * 132),
        ("chain_code", ctypes.c_ubyte * 64),
        ("depth", ctypes.c_uint8),
        ("parent_fp", ctypes.c_ubyte * 4),
        ("child_num", ctypes.c_uint32),
    ]


class SPRecipient(ctypes.Structure):
    _fields_ = [
        ("scan_pubkey", ctypes.c_ubyte * 132),
        ("spend_pubkey", ctypes.c_ubyte * 132),
        ("index", ctypes.c_size_t),
    ]


def load_c_lib():
    ext = "dylib" if platform.system() == "Darwin" else "so"
    path = os.path.join(os.path.dirname(__file__), "..", "build", f"libsecp521r1.{ext}")
    lib = ctypes.CDLL(path)
    c_vp, c_cp, c_sz, c_ui, c_i = ctypes.c_void_p, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_uint, ctypes.c_int

    lib.secp521r1_context_create.argtypes = [c_ui]
    lib.secp521r1_context_create.restype = c_vp
    lib.secp521r1_context_randomize.argtypes = [c_vp, c_cp]
    lib.secp521r1_context_destroy.argtypes = [c_vp]

    lib.secp521r1_ec_pubkey_create.argtypes = [c_vp, c_cp, c_cp]
    lib.secp521r1_ec_pubkey_serialize.argtypes = [c_vp, c_cp, ctypes.POINTER(c_sz), c_cp, c_ui]
    lib.secp521r1_ec_pubkey_tweak_add.argtypes = [c_vp, c_cp, c_cp]
    lib.secp521r1_ec_pubkey_tweak_mul.argtypes = [c_vp, c_cp, c_cp]
    lib.secp521r1_ec_pubkey_combine.argtypes = [c_vp, c_cp, ctypes.POINTER(c_vp), c_sz]

    lib.secp521r1_ecdsa_sign.argtypes = [c_vp, c_cp, c_cp, c_cp, c_vp, c_vp]
    lib.secp521r1_ecdsa_verify.argtypes = [c_vp, c_cp, c_cp, c_cp]
    lib.secp521r1_ecdsa_signature_serialize_compact.argtypes = [c_vp, c_cp, c_cp]
    lib.secp521r1_ecdsa_signature_serialize_der.argtypes = [c_vp, c_cp, ctypes.POINTER(c_sz), c_cp]
    lib.secp521r1_ecdsa_signature_parse_der.argtypes = [c_vp, c_cp, c_cp, c_sz]

    lib.secp521r1_ecdh.argtypes = [c_vp, c_cp, c_cp, c_cp, c_vp, c_vp]

    lib.secp521r1_ecdsa_sign_recoverable.argtypes = [c_vp, c_cp, c_cp, c_cp, c_vp, c_vp]
    lib.secp521r1_ecdsa_recoverable_signature_serialize_compact.argtypes = [c_vp, c_cp, ctypes.POINTER(c_i), c_cp]
    lib.secp521r1_ecdsa_recover.argtypes = [c_vp, c_cp, c_cp, c_cp]

    lib.secp521r1_keypair_create.argtypes = [c_vp, c_cp, c_cp]
    lib.secp521r1_keypair_pub.argtypes = [c_vp, c_cp, c_cp]
    lib.secp521r1_keypair_xonly_pub.argtypes = [c_vp, c_cp, ctypes.POINTER(c_i), c_cp]
    lib.secp521r1_keypair_xonly_tweak_add.argtypes = [c_vp, c_cp, c_cp]
    lib.secp521r1_xonly_pubkey_from_pubkey.argtypes = [c_vp, c_cp, ctypes.POINTER(c_i), c_cp]
    lib.secp521r1_xonly_pubkey_serialize.argtypes = [c_vp, c_cp, c_cp]
    lib.secp521r1_xonly_pubkey_tweak_add.argtypes = [c_vp, c_cp, c_cp, c_cp]

    lib.secp521r1_schnorrsig_sign64.argtypes = [c_vp, c_cp, c_cp, c_cp, c_cp]
    lib.secp521r1_schnorrsig_verify.argtypes = [c_vp, c_cp, c_cp, c_sz, c_cp]

    lib.secp521r1_musig_pubkey_agg.argtypes = [c_vp, c_cp, c_cp, ctypes.POINTER(c_vp), c_sz]
    lib.secp521r1_musig_pubkey_ec_tweak_add.argtypes = [c_vp, c_cp, c_cp, c_cp]
    lib.secp521r1_musig_pubkey_xonly_tweak_add.argtypes = [c_vp, c_cp, c_cp, c_cp]
    lib.secp521r1_musig_nonce_gen.argtypes = [c_vp, c_cp, c_cp, c_cp, c_cp, c_cp, c_cp, c_cp, c_cp]
    lib.secp521r1_musig_nonce_agg.argtypes = [c_vp, c_cp, ctypes.POINTER(c_vp), c_sz]
    lib.secp521r1_musig_nonce_process.argtypes = [c_vp, c_cp, c_cp, c_cp, c_cp]
    lib.secp521r1_musig_partial_sign.argtypes = [c_vp, c_cp, c_cp, c_cp, c_cp, c_cp]
    lib.secp521r1_musig_partial_sig_verify.argtypes = [c_vp, c_cp, c_cp, c_cp, c_cp, c_cp]
    lib.secp521r1_musig_partial_sig_agg.argtypes = [c_vp, c_cp, c_cp, ctypes.POINTER(c_vp), c_sz]

    lib.secp521r1_silentpayments_recipient_create_label_tweak.argtypes = [c_vp, c_cp, c_cp, ctypes.c_uint32]
    lib.secp521r1_silentpayments_recipient_create_labeled_spend_pubkey.argtypes = [c_vp, c_cp, c_cp, c_cp]
    lib.secp521r1_silentpayments_sender_create_outputs.argtypes = [c_vp, ctypes.POINTER(c_vp), ctypes.POINTER(c_vp), c_sz, c_cp, c_sz, ctypes.POINTER(c_vp), c_sz]
    lib.secp521r1_silentpayments_recipient_create_shared_secret.argtypes = [c_vp, c_cp, c_cp, ctypes.POINTER(c_vp), c_sz, c_cp, c_sz]
    lib.secp521r1_silentpayments_recipient_create_spend_seckey.argtypes = [c_vp, c_cp, c_cp, c_cp, c_cp, ctypes.c_uint32]

    lib.secp521r1_ellswift_create.argtypes = [c_vp, c_cp, c_cp, c_cp]
    lib.secp521r1_ellswift_decode.argtypes = [c_vp, c_cp, c_cp]
    lib.secp521r1_ellswift_xdh.argtypes = [c_vp, c_cp, c_cp, c_cp, c_cp, c_i, c_vp, c_vp]

    lib.secp521r1_bip32_master.argtypes = [c_vp, ctypes.POINTER(Bip32Xprv), c_cp, c_sz]
    lib.secp521r1_bip32_neuter.argtypes = [c_vp, ctypes.POINTER(Bip32Xpub), ctypes.POINTER(Bip32Xprv)]
    lib.secp521r1_bip32_ckd_priv.argtypes = [c_vp, ctypes.POINTER(Bip32Xprv), ctypes.POINTER(Bip32Xprv), ctypes.c_uint32]
    lib.secp521r1_bip32_ckd_pub.argtypes = [c_vp, ctypes.POINTER(Bip32Xpub), ctypes.POINTER(Bip32Xpub), ctypes.c_uint32]
    lib.secp521r1_base58check_encode.argtypes = [c_cp, ctypes.POINTER(c_sz), c_cp, c_sz]
    lib.secp521r1_base58check_decode.argtypes = [c_cp, ctypes.POINTER(c_sz), c_cp]
    lib.secp521r1_bip32_xprv_serialize.argtypes = [c_vp, c_cp, ctypes.POINTER(c_sz), ctypes.POINTER(Bip32Xprv), ctypes.c_uint32]
    lib.secp521r1_bip32_xprv_parse.argtypes = [c_vp, ctypes.POINTER(Bip32Xprv), ctypes.POINTER(ctypes.c_uint32), c_cp]
    lib.secp521r1_bip32_xpub_serialize.argtypes = [c_vp, c_cp, ctypes.POINTER(c_sz), ctypes.POINTER(Bip32Xpub), ctypes.c_uint32]
    lib.secp521r1_bip32_xpub_parse.argtypes = [c_vp, ctypes.POINTER(Bip32Xpub), ctypes.POINTER(ctypes.c_uint32), c_cp]

    lib.secp521r1_p2mr_leaf_hash.argtypes = [c_vp, c_cp, ctypes.c_uint8, c_cp, c_sz]
    lib.secp521r1_p2mr_branch_hash.argtypes = [c_vp, c_cp, c_cp, c_cp]
    lib.secp521r1_bech32m_encode.argtypes = [c_cp, ctypes.POINTER(c_sz), c_cp, c_cp, c_sz]
    lib.secp521r1_bech32m_decode.argtypes = [c_cp, ctypes.POINTER(c_sz), c_cp, ctypes.POINTER(c_sz), c_cp]
    lib.secp521r1_p2mr_address_encode.argtypes = [c_cp, ctypes.POINTER(c_sz), c_cp, c_cp]
    lib.secp521r1_p2mr_address_decode.argtypes = [c_cp, c_cp, c_cp]

    lib.secp521r1_sha256_hash.argtypes = [c_cp, c_cp, c_sz]
    lib.secp521r1_hmac_sha256_mac.argtypes = [c_cp, c_cp, c_sz, c_cp, c_sz]
    lib.secp521r1_shrincs_sf_root_gen.argtypes = [c_cp, c_cp, c_cp, ctypes.c_uint8, ctypes.c_uint8]
    lib.secp521r1_shrincs_keygen.argtypes = [c_cp, c_cp, c_cp, ctypes.c_uint8, ctypes.c_uint8]
    lib.secp521r1_shrincs_sign.argtypes = [c_cp, ctypes.POINTER(c_sz), c_cp, c_sz, c_cp, c_sz, c_cp, ctypes.POINTER(ctypes.c_uint64), c_cp]
    lib.secp521r1_shrincs_verify.argtypes = [c_cp, c_sz, c_cp, c_sz, c_cp, c_sz, c_cp]
    lib.secp521r1_hybrid_pqc_verify.argtypes = [c_vp, c_cp, c_cp, c_cp, c_sz, c_cp, c_sz, c_cp, c_sz, c_cp]
    lib.secp521r1_schnorrsig_sign_custom.argtypes = [c_vp, c_cp, c_cp, c_sz, c_cp, c_vp]
    return lib


def pubkey_xy_hex(lib, ctx, pk) -> tuple[str, str]:
    buf = ctypes.create_string_buffer(133)
    ln = ctypes.c_size_t(133)
    assert lib.secp521r1_ec_pubkey_serialize(ctx, buf, ctypes.byref(ln), pk, SECP521R1_EC_UNCOMPRESSED) == 1
    assert ln.value == 133 and buf.raw[0] == 0x04
    return buf.raw[1:67].hex(), buf.raw[67:133].hex()


def main():
    seed = int(os.environ.get("FUZZ_SEED", "5212026"))
    rng = random.Random(seed)
    root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
    oracle_path = os.path.join(root, "proofs", ".lake", "build", "bin", "secp521r1_spec")

    oracle = LeanOracle(oracle_path)
    lib = load_c_lib()
    ctx = lib.secp521r1_context_create(SECP521R1_CONTEXT_SIGN | SECP521R1_CONTEXT_VERIFY)
    assert ctx
    assert lib.secp521r1_context_randomize(ctx, rng.randbytes(64)) == 1

    # 1. Adversarial + random pubkey creation (4-tooth comb + blinding vs Lean affine mul)
    edge_scalars = [
        1, 2, 3, 7, (1 << 58) - 1, 1 << 58, (1 << 131) - 1, 1 << 131,
        (1 << 262) - 1, 1 << 262, (1 << 393) - 1, 1 << 393, (1 << 520) - 1,
        1 << 520, N - 3, N - 2, N - 1,
    ]
    fuzz_scalars = edge_scalars + [rng.randrange(1, N) for _ in range(100)]
    for d in fuzz_scalars:
        sk = d.to_bytes(66, "big")
        pk = ctypes.create_string_buffer(132)
        assert lib.secp521r1_ec_pubkey_create(ctx, pk, sk) == 1
        cx, cy = pubkey_xy_hex(lib, ctx, pk)
        assert oracle.query(f"pubkey {sk.hex()}") == f"{cx} {cy}", f"pubkey mismatch for d={hex(d)}"
    print(f"[PASS] diff-fuzz pubkey_create: {len(fuzz_scalars)} adversarial + random keys match Lean 4!")

    # 2. ECDH (C ecmult_const vs Lean)
    for _ in range(40):
        da, db = rng.randrange(1, N), rng.randrange(1, N)
        ska, skb = da.to_bytes(66, "big"), db.to_bytes(66, "big")
        pkb = ctypes.create_string_buffer(132)
        assert lib.secp521r1_ec_pubkey_create(ctx, pkb, skb) == 1
        bx, by = pubkey_xy_hex(lib, ctx, pkb)
        c_secret = ctypes.create_string_buffer(64)
        assert lib.secp521r1_ecdh(ctx, c_secret, pkb, ska, None, None) == 1
        sx, sy = oracle.query(f"ecdh {ska.hex()} {bx} {by}").split()
        expected = hashlib.sha512(bytes([0x02 | (int(sy, 16) & 1)]) + bytes.fromhex(sx)).digest()
        assert c_secret.raw == expected
    print("[PASS] diff-fuzz ecdh: 40 random pairs match Lean 4!")

    # 3. Tweaks & RCB Alg 4 + Alg 5 mixed addition
    for _ in range(40):
        d1, d2, tw = rng.randrange(1, N), rng.randrange(1, N), rng.randrange(1, N)
        pk1, pk2 = ctypes.create_string_buffer(132), ctypes.create_string_buffer(132)
        assert lib.secp521r1_ec_pubkey_create(ctx, pk1, d1.to_bytes(66, "big")) == 1
        assert lib.secp521r1_ec_pubkey_create(ctx, pk2, d2.to_bytes(66, "big")) == 1
        x1, y1 = pubkey_xy_hex(lib, ctx, pk1)
        x2, y2 = pubkey_xy_hex(lib, ctx, pk2)

        pk_add = ctypes.create_string_buffer(pk1.raw, 132)
        assert lib.secp521r1_ec_pubkey_tweak_add(ctx, pk_add, tw.to_bytes(66, "big")) == 1
        ax, ay = pubkey_xy_hex(lib, ctx, pk_add)
        assert oracle.query(f"tweak_add {x1} {y1} {tw:0132x}") == f"{ax} {ay}"

        pk_mul = ctypes.create_string_buffer(pk1.raw, 132)
        assert lib.secp521r1_ec_pubkey_tweak_mul(ctx, pk_mul, tw.to_bytes(66, "big")) == 1
        mx, my = pubkey_xy_hex(lib, ctx, pk_mul)
        assert oracle.query(f"tweak_mul {x1} {y1} {tw:0132x}") == f"{mx} {my}"

        comb = ctypes.create_string_buffer(132)
        arr = (ctypes.c_void_p * 2)(ctypes.addressof(pk1), ctypes.addressof(pk2))
        assert lib.secp521r1_ec_pubkey_combine(ctx, comb, arr, 2) == 1
        rx, ry = pubkey_xy_hex(lib, ctx, comb)
        assert oracle.query(f"rcb_add {x1} {y1} {x2} {y2}") == f"{rx} {ry}"
        assert oracle.query(f"rcb_add_mixed {x1} {y1} {x2} {y2}") == f"{rx} {ry}"
    print("[PASS] diff-fuzz tweaks & RCB Alg 4/5 addition: 40 random triples match Lean 4!")

    # 4. ECDSA + DER + Recovery + Extrakeys + Schnorr
    seen_even_recid, seen_odd_recid = False, False
    for _ in range(30):
        d = rng.randrange(1, N)
        tw = rng.randrange(1, N)
        sk = d.to_bytes(66, "big")
        msg = rng.randbytes(64)
        aux = rng.randbytes(64)

        pk = ctypes.create_string_buffer(132)
        assert lib.secp521r1_ec_pubkey_create(ctx, pk, sk) == 1
        px, py = pubkey_xy_hex(lib, ctx, pk)

        # ECDSA + DER
        sig, sig_rt = ctypes.create_string_buffer(132), ctypes.create_string_buffer(132)
        compact, der = ctypes.create_string_buffer(132), ctypes.create_string_buffer(139)
        assert lib.secp521r1_ecdsa_sign(ctx, sig, msg, sk, None, None) == 1
        derlen = ctypes.c_size_t(139)
        assert lib.secp521r1_ecdsa_signature_serialize_der(ctx, der, ctypes.byref(derlen), sig) == 1
        assert lib.secp521r1_ecdsa_signature_parse_der(ctx, sig_rt, der.raw[:derlen.value], derlen.value) == 1
        assert lib.secp521r1_ecdsa_signature_serialize_compact(ctx, compact, sig_rt) == 1
        r_hex, s_hex = compact.raw[:66].hex(), compact.raw[66:].hex()
        assert oracle.query(f"ecdsa_verify {r_hex} {s_hex} {msg.hex()} {px} {py}") == "1"
        bad_msg = bytes([msg[0] ^ 1]) + msg[1:]
        assert oracle.query(f"ecdsa_verify {r_hex} {s_hex} {bad_msg.hex()} {px} {py}") == "0"

        # ECDSA Recovery (C sign_recoverable + recover vs Lean ecdsa_recover)
        rsig = ctypes.create_string_buffer(133)
        rcomp = ctypes.create_string_buffer(132)
        recid = ctypes.c_int(-1)
        rec_pk = ctypes.create_string_buffer(132)
        assert lib.secp521r1_ecdsa_sign_recoverable(ctx, rsig, msg, sk, None, None) == 1
        assert lib.secp521r1_ecdsa_recoverable_signature_serialize_compact(ctx, rcomp, ctypes.byref(recid), rsig) == 1
        assert lib.secp521r1_ecdsa_recover(ctx, rec_pk, rsig, msg) == 1
        if recid.value & 1:
            seen_odd_recid = True
        else:
            seen_even_recid = True
        rcx, rcy = pubkey_xy_hex(lib, ctx, rec_pk)
        assert (rcx, rcy) == (px, py)
        assert oracle.query(f"ecdsa_recover {rcomp.raw[:66].hex()} {rcomp.raw[66:].hex()} {recid.value} {msg.hex()}") == f"{px} {py}"

        # Extrakeys x-only tweak + keypair tweak vs Lean xonly_tweak_add
        kp = ctypes.create_string_buffer(198)
        xpk, xpk66 = ctypes.create_string_buffer(132), ctypes.create_string_buffer(66)
        out_pk, kp_out_pk = ctypes.create_string_buffer(132), ctypes.create_string_buffer(132)
        assert lib.secp521r1_keypair_create(ctx, kp, sk) == 1
        assert lib.secp521r1_keypair_xonly_pub(ctx, xpk, None, kp) == 1
        assert lib.secp521r1_xonly_pubkey_serialize(ctx, xpk66, xpk) == 1
        assert lib.secp521r1_xonly_pubkey_tweak_add(ctx, out_pk, xpk, tw.to_bytes(66, "big")) == 1
        ox, oy = pubkey_xy_hex(lib, ctx, out_pk)
        assert oracle.query(f"xonly_tweak_add {xpk66.raw.hex()} {tw:0132x}") == f"{ox} {oy} {int(oy, 16) & 1}"

        # Schnorr sign -> Lean verify
        ssig = ctypes.create_string_buffer(132)
        assert lib.secp521r1_schnorrsig_sign64(ctx, ssig, msg, kp, aux) == 1
        e_hex = tagged_sha512(b"BIP0340/challenge", ssig.raw[:66] + xpk66.raw + msg).hex()
        assert oracle.query(f"schnorr_verify {ssig.raw[:66].hex()} {ssig.raw[66:].hex()} {e_hex} {xpk66.raw.hex()}") == "1"

        assert lib.secp521r1_keypair_xonly_tweak_add(ctx, kp, tw.to_bytes(66, "big")) == 1
        assert lib.secp521r1_keypair_pub(ctx, kp_out_pk, kp) == 1
        assert pubkey_xy_hex(lib, ctx, kp_out_pk) == (ox, oy)
    assert seen_even_recid and seen_odd_recid
    print("[PASS] diff-fuzz ECDSA, DER, Recovery, Extrakeys & Schnorr: 30 random rounds match Lean 4!")

    # 5. MuSig2 (3-of-3 with duplicate key + chained plain & x-only tweaks -> verified by Lean 4)
    for _ in range(15):
        sks = [rng.randrange(1, N).to_bytes(66, "big"), rng.randrange(1, N).to_bytes(66, "big")]
        sks.append(sks[0])  # duplicate key exercises second-unique-key = 1 optimization
        msg = rng.randbytes(64)
        tw_plain = rng.randrange(1, N).to_bytes(66, "big")
        tw_xonly = rng.randrange(1, N).to_bytes(66, "big")

        kps, pks = [], []
        for s in sks:
            kp = ctypes.create_string_buffer(198)
            pk = ctypes.create_string_buffer(132)
            assert lib.secp521r1_keypair_create(ctx, kp, s) == 1
            assert lib.secp521r1_keypair_pub(ctx, pk, kp) == 1
            kps.append(kp)
            pks.append(pk)

        agg_xpk = ctypes.create_string_buffer(132)
        cache = ctypes.create_string_buffer(340)
        pk_arr = (ctypes.c_void_p * 3)(*[ctypes.addressof(p) for p in pks])
        assert lib.secp521r1_musig_pubkey_agg(ctx, agg_xpk, cache, pk_arr, 3) == 1

        mid_pk = ctypes.create_string_buffer(132)
        fin_pk = ctypes.create_string_buffer(132)
        fin_xpk = ctypes.create_string_buffer(132)
        fin_xpk66 = ctypes.create_string_buffer(66)
        assert lib.secp521r1_musig_pubkey_ec_tweak_add(ctx, mid_pk, cache, tw_plain) == 1
        assert lib.secp521r1_musig_pubkey_xonly_tweak_add(ctx, fin_pk, cache, tw_xonly) == 1
        assert lib.secp521r1_xonly_pubkey_from_pubkey(ctx, fin_xpk, None, fin_pk) == 1
        assert lib.secp521r1_xonly_pubkey_serialize(ctx, fin_xpk66, fin_xpk) == 1

        # Cross-check C's x-only tweak step on mid_pk against Lean xonly_tweak_add
        mx, _ = pubkey_xy_hex(lib, ctx, mid_pk)
        fx, fy = pubkey_xy_hex(lib, ctx, fin_pk)
        assert oracle.query(f"xonly_tweak_add {mx} {tw_xonly.hex()}") == f"{fx} {fy} {int(fy, 16) & 1}"

        secnonces, pubnonces = [], []
        for i in range(3):
            sn = ctypes.create_string_buffer(268)
            pn = ctypes.create_string_buffer(268)
            rnd = ctypes.create_string_buffer(rng.randbytes(64), 64)
            assert lib.secp521r1_musig_nonce_gen(ctx, sn, pn, rnd, sks[i], pks[i], msg, cache, None) == 1
            secnonces.append(sn)
            pubnonces.append(pn)

        aggnonce = ctypes.create_string_buffer(270)
        pn_arr = (ctypes.c_void_p * 3)(*[ctypes.addressof(p) for p in pubnonces])
        assert lib.secp521r1_musig_nonce_agg(ctx, aggnonce, pn_arr, 3) == 1

        session = ctypes.create_string_buffer(272)
        assert lib.secp521r1_musig_nonce_process(ctx, session, aggnonce, msg, cache) == 1

        psigs = []
        for i in range(3):
            ps = ctypes.create_string_buffer(70)
            assert lib.secp521r1_musig_partial_sign(ctx, ps, secnonces[i], kps[i], cache, session) == 1
            assert lib.secp521r1_musig_partial_sig_verify(ctx, ps, pubnonces[i], pks[i], cache, session) == 1
            psigs.append(ps)

        final_sig = ctypes.create_string_buffer(132)
        ps_arr = (ctypes.c_void_p * 3)(*[ctypes.addressof(p) for p in psigs])
        assert lib.secp521r1_musig_partial_sig_agg(ctx, final_sig, session, ps_arr, 3) == 1
        assert lib.secp521r1_schnorrsig_verify(ctx, final_sig, msg, 64, fin_xpk) == 1

        # Verify C's aggregated MuSig2 signature directly with Lean 4's Schnorr verifier!
        e_hex = tagged_sha512(b"BIP0340/challenge", final_sig.raw[:66] + fin_xpk66.raw + msg).hex()
        assert oracle.query(f"schnorr_verify {final_sig.raw[:66].hex()} {final_sig.raw[66:].hex()} {e_hex} {fin_xpk66.raw.hex()}") == "1"
    print("[PASS] diff-fuzz MuSig2 (3-of-3 + dup key + plain & xonly tweaks): 15 sessions match Lean 4!")

    # 6. Silent Payments (multi-input, unlabeled + labeled outputs, spend keys verified by Lean 4)
    for _ in range(15):
        in_sk0 = rng.randrange(1, N).to_bytes(66, "big")
        in_sk1 = rng.randrange(1, N).to_bytes(66, "big")
        scan_sk = rng.randrange(1, N).to_bytes(66, "big")
        spend_sk = rng.randrange(1, N).to_bytes(66, "big")
        outpoint = rng.randbytes(36)

        in_pk0, in_pk1 = ctypes.create_string_buffer(132), ctypes.create_string_buffer(132)
        scan_pk, spend_pk = ctypes.create_string_buffer(132), ctypes.create_string_buffer(132)
        assert lib.secp521r1_ec_pubkey_create(ctx, in_pk0, in_sk0) == 1
        assert lib.secp521r1_ec_pubkey_create(ctx, in_pk1, in_sk1) == 1
        assert lib.secp521r1_ec_pubkey_create(ctx, scan_pk, scan_sk) == 1
        assert lib.secp521r1_ec_pubkey_create(ctx, spend_pk, spend_sk) == 1

        lbl_tw = ctypes.create_string_buffer(66)
        lbl_spend_pk = ctypes.create_string_buffer(132)
        assert lib.secp521r1_silentpayments_recipient_create_label_tweak(ctx, lbl_tw, scan_sk, 42) == 1
        assert lib.secp521r1_silentpayments_recipient_create_labeled_spend_pubkey(ctx, lbl_spend_pk, spend_pk, lbl_tw) == 1

        r0, r1 = SPRecipient(), SPRecipient()
        ctypes.memmove(r0.scan_pubkey, scan_pk, 132)
        ctypes.memmove(r0.spend_pubkey, spend_pk, 132)
        r0.index = 0
        ctypes.memmove(r1.scan_pubkey, scan_pk, 132)
        ctypes.memmove(r1.spend_pubkey, lbl_spend_pk, 132)
        r1.index = 1

        out0, out1 = ctypes.create_string_buffer(132), ctypes.create_string_buffer(132)
        outs_arr = (ctypes.c_void_p * 2)(ctypes.addressof(out0), ctypes.addressof(out1))
        recs_arr = (ctypes.c_void_p * 2)(ctypes.addressof(r0), ctypes.addressof(r1))
        sks_buf0, sks_buf1 = ctypes.create_string_buffer(in_sk0, 66), ctypes.create_string_buffer(in_sk1, 66)
        sks_arr = (ctypes.c_void_p * 2)(ctypes.addressof(sks_buf0), ctypes.addressof(sks_buf1))
        assert lib.secp521r1_silentpayments_sender_create_outputs(ctx, outs_arr, recs_arr, 2, outpoint, 36, sks_arr, 2) == 1

        ss = ctypes.create_string_buffer(132)
        in_arr = (ctypes.c_void_p * 2)(ctypes.addressof(in_pk0), ctypes.addressof(in_pk1))
        assert lib.secp521r1_silentpayments_recipient_create_shared_secret(ctx, ss, scan_sk, in_arr, 2, outpoint, 36) == 1

        for k_idx, (out_xpk, ltw) in enumerate([(out0, None), (out1, lbl_tw)]):
            out_sk = ctypes.create_string_buffer(66)
            assert lib.secp521r1_silentpayments_recipient_create_spend_seckey(ctx, out_sk, ss, spend_sk, ltw, k_idx) == 1
            out_x66 = ctypes.create_string_buffer(66)
            assert lib.secp521r1_xonly_pubkey_serialize(ctx, out_x66, out_xpk) == 1
            # Verify Lean 4 derives the exact same x-coordinate from out_sk!
            lx, _ = oracle.query(f"pubkey {out_sk.raw.hex()}").split()
            assert lx == out_x66.raw.hex()
    print("[PASS] diff-fuzz Silent Payments (multi-input, unlabeled + labeled): 15 txs match Lean 4!")

    # 7. ElligatorSwift decode + XDH (C vs Lean ellswift_decode + ecdh)
    for i in range(40):
        if i < 20:
            ell = rng.randbytes(132)
            pk = ctypes.create_string_buffer(132)
            c_ok = lib.secp521r1_ellswift_decode(ctx, pk, ell)
            lean_res = oracle.query(f"ellswift_decode {ell[:66].hex()} {ell[66:].hex()}")
            if c_ok == 0:
                assert lean_res == "inf"
            else:
                cx, cy = pubkey_xy_hex(lib, ctx, pk)
                assert lean_res == f"{cx} {cy}"
        else:
            da, db = rng.randrange(1, N), rng.randrange(1, N)
            ska, skb = da.to_bytes(66, "big"), db.to_bytes(66, "big")
            ell_a, ell_b = ctypes.create_string_buffer(132), ctypes.create_string_buffer(132)
            assert lib.secp521r1_ellswift_create(ctx, ell_a, ska, rng.randbytes(64)) == 1
            assert lib.secp521r1_ellswift_create(ctx, ell_b, skb, rng.randbytes(64)) == 1
            xdh_a, xdh_b = ctypes.create_string_buffer(64), ctypes.create_string_buffer(64)
            assert lib.secp521r1_ellswift_xdh(ctx, xdh_a, ell_a, ell_b, ska, 0, None, None) == 1
            assert lib.secp521r1_ellswift_xdh(ctx, xdh_b, ell_a, ell_b, skb, 1, None, None) == 1
            assert xdh_a.raw == xdh_b.raw
            bx, by = oracle.query(f"ellswift_decode {ell_b.raw[:66].hex()} {ell_b.raw[66:].hex()}").split()
            sx, _ = oracle.query(f"ecdh {ska.hex()} {bx} {by}").split()
            expected = tagged_sha512(b"bip324_ellswift_xonly_ecdh", ell_a.raw + ell_b.raw + bytes.fromhex(sx))
            assert xdh_a.raw == expected
    print("[PASS] diff-fuzz ElligatorSwift decode & XDH: 40 checks match Lean 4!")

    # 8. Limb-level feMul & 1042-bit scalar reduction
    edge_fe = [0, 1, 2, (1 << 58) - 1, 1 << 58, 1 << 520, P - 2, P - 1]
    for a in edge_fe:
        for b in edge_fe:
            assert int(oracle.query(f"fe_mul {a:0132x} {b:0132x}"), 16) == (a * b) % P
    for _ in range(100):
        a, b = rng.randrange(0, P), rng.randrange(0, P)
        assert int(oracle.query(f"fe_mul {a:0132x} {b:0132x}"), 16) == (a * b) % P
    for p_val in [0, 1, N - 1, N, N + 1, (1 << 521) - 1, 1 << 521, (1 << 1024) - 1, (1 << 1042) - 1] + [
        rng.randrange(0, 1 << 1042) for _ in range(100)
    ]:
        assert int(oracle.query(f"scalar_reduce1042 {p_val:x}"), 16) == p_val % N
    print("[PASS] diff-fuzz Lean 9x58 feMul & 1042-bit scalar reduce: 273 checks exact!")

    # 9. Canonical ASN.1 DER encode/decode (C vs Lean der_encode/der_decode)
    for _ in range(30):
        sk = rng.randrange(1, N).to_bytes(66, "big")
        msg64 = rng.randbytes(64)
        sig = ctypes.create_string_buffer(132)
        compact = ctypes.create_string_buffer(132)
        der_c = ctypes.create_string_buffer(139)
        der_len = ctypes.c_size_t(139)
        assert lib.secp521r1_ecdsa_sign(ctx, sig, msg64, sk, None, None) == 1
        assert lib.secp521r1_ecdsa_signature_serialize_compact(ctx, compact, sig) == 1
        assert lib.secp521r1_ecdsa_signature_serialize_der(ctx, der_c, ctypes.byref(der_len), sig) == 1
        r_hex, s_hex = compact.raw[:66].hex(), compact.raw[66:].hex()
        lean_der = oracle.query(f"der_encode {r_hex} {s_hex}")
        assert der_c.raw[:der_len.value].hex() == lean_der
        assert oracle.query(f"der_decode {lean_der}") == f"{r_hex} {s_hex}"
    print("[PASS] diff-fuzz canonical ASN.1 DER: 30 checks match Lean 4!")

    # 10. BIP-32 over P-521 (C vs Lean bip32_master/bip32_ckd_priv/bip32_ckd_pub)
    for _ in range(15):
        seed_b = rng.randbytes(rng.choice([16, 32, 64]))
        m = Bip32Xprv()
        assert lib.secp521r1_bip32_master(ctx, ctypes.byref(m), seed_b, len(seed_b)) == 1
        lm_k, lm_cc = oracle.query(f"bip32_master {seed_b.hex()}").split()
        assert bytes(m.key).hex() == lm_k and bytes(m.chain_code).hex() == lm_cc

        mp = Bip32Xpub()
        assert lib.secp521r1_bip32_neuter(ctx, ctypes.byref(mp), ctypes.byref(m)) == 1
        m_pk_buf = ctypes.create_string_buffer(bytes(mp.pubkey), 132)
        mpx, mpy = pubkey_xy_hex(lib, ctx, m_pk_buf)

        # Normal child: C priv == Lean priv == C pub == Lean pub
        idx = rng.randrange(0, 1 << 31)
        cp_priv = Bip32Xprv()
        cp_pub = Bip32Xpub()
        assert lib.secp521r1_bip32_ckd_priv(ctx, ctypes.byref(cp_priv), ctypes.byref(m), idx) == 1
        assert lib.secp521r1_bip32_ckd_pub(ctx, ctypes.byref(cp_pub), ctypes.byref(mp), idx) == 1
        lk, lcc = oracle.query(f"bip32_ckd_priv {lm_k} {lm_cc} {idx}").split()
        assert bytes(cp_priv.key).hex() == lk and bytes(cp_priv.chain_code).hex() == lcc
        lpx, lpy, lpcc = oracle.query(f"bip32_ckd_pub {mpx} {mpy} {lm_cc} {idx}").split()
        c_pk_buf = ctypes.create_string_buffer(bytes(cp_pub.pubkey), 132)
        cpx, cpy = pubkey_xy_hex(lib, ctx, c_pk_buf)
        assert (cpx, cpy, bytes(cp_pub.chain_code).hex()) == (lpx, lpy, lpcc)

        # Hardened child: C priv == Lean priv, both pub reject
        hidx = (1 << 31) + rng.randrange(0, 10000)
        assert lib.secp521r1_bip32_ckd_priv(ctx, ctypes.byref(cp_priv), ctypes.byref(m), hidx) == 1
        hk, hcc = oracle.query(f"bip32_ckd_priv {lm_k} {lm_cc} {hidx}").split()
        assert bytes(cp_priv.key).hex() == hk and bytes(cp_priv.chain_code).hex() == hcc
        assert lib.secp521r1_bip32_ckd_pub(ctx, ctypes.byref(cp_pub), ctypes.byref(mp), hidx) == 0
        assert oracle.query(f"bip32_ckd_pub {mpx} {mpy} {lm_cc} {hidx}") == "err"
    print("[PASS] diff-fuzz BIP-32 over P-521: 15 chains match Lean 4!")

    # 11. P2MR leaf & sorted branch hashes (C vs Lean p2mr_leaf_hash/p2mr_branch_hash)
    for _ in range(30):
        ver = rng.choice([0xc2, 0xc4])
        scr = rng.randbytes(rng.randrange(0, 300))
        lh_c = ctypes.create_string_buffer(32)
        assert lib.secp521r1_p2mr_leaf_hash(ctx, lh_c, ver, scr, len(scr)) == 1
        lean_lh = oracle.query(f"p2mr_leaf_hash {ver:02x}" + (f" {scr.hex()}" if scr else ""))
        assert lh_c.raw.hex() == lean_lh

        sib = rng.randbytes(32)
        bh_c = ctypes.create_string_buffer(32)
        assert lib.secp521r1_p2mr_branch_hash(ctx, bh_c, lh_c.raw, sib) == 1
        assert bh_c.raw.hex() == oracle.query(f"p2mr_branch_hash {lh_c.raw.hex()} {sib.hex()}")
        assert bh_c.raw.hex() == oracle.query(f"p2mr_branch_hash {sib.hex()} {lh_c.raw.hex()}")
    print("[PASS] diff-fuzz P2MR leaf & branch hashes: 30 checks match Lean 4!")

    # 12. SHA-256, HMAC-SHA-256, SHRINCS (UXMSS, BXMSS, stateless SLH-DSA), and Hybrid PQC leaves
    for _ in range(20):
        m_b = rng.randbytes(rng.randrange(0, 200))
        k_b = rng.randbytes(rng.randrange(1, 100))
        out32 = ctypes.create_string_buffer(32)
        assert lib.secp521r1_sha256_hash(out32, m_b, len(m_b)) == 1
        assert out32.raw.hex() == oracle.query("sha256" + (f" {m_b.hex()}" if m_b else ""))
        assert lib.secp521r1_hmac_sha256_mac(out32, k_b, len(k_b), m_b, len(m_b)) == 1
        assert out32.raw.hex() == oracle.query(f"hmac_sha256 {k_b.hex()}" + (f" {m_b.hex()}" if m_b else ""))

    for shape, depth, ctrs in [(0, 3, [0, 2, 3]), (1, 2, [0, 3])]:
        s_seed = rng.randbytes(48)
        s_sk = ctypes.create_string_buffer(82)
        s_pk = ctypes.create_string_buffer(48)
        assert lib.secp521r1_shrincs_keygen(s_sk, s_pk, s_seed, shape, depth) == 1
        # Check sf_root matches Lean
        sf_c = ctypes.create_string_buffer(16)
        assert lib.secp521r1_shrincs_sf_root_gen(sf_c, s_seed[:16], s_seed[32:48], shape, depth) == 1
        assert sf_c.raw.hex() == oracle.query(f"shrincs_sf_root {s_seed[:16].hex()} {s_seed[32:48].hex()} {shape} {depth}")
        assert sf_c.raw == s_pk.raw[32:48]

        msg_b = rng.randbytes(32)
        ctx_b = rng.randbytes(8)
        for ctr_val in ctrs:
            sig_buf = ctypes.create_string_buffer(5777)
            sig_len = ctypes.c_size_t(5777)
            ctr_c = ctypes.c_uint64(ctr_val)
            assert lib.secp521r1_shrincs_sign(sig_buf, ctypes.byref(sig_len), msg_b, len(msg_b), ctx_b, len(ctx_b), s_sk, ctypes.byref(ctr_c), None) == 1
            lean_sig = oracle.query(f"shrincs_sign {msg_b.hex()} {ctx_b.hex()} {s_sk.raw.hex()} {ctr_val}")
            assert sig_buf.raw[:sig_len.value].hex() == lean_sig
            assert lib.secp521r1_shrincs_verify(msg_b, len(msg_b), sig_buf.raw[:sig_len.value], sig_len.value, ctx_b, len(ctx_b), s_pk) == 1
            assert oracle.query(f"shrincs_verify {msg_b.hex()} {lean_sig} {ctx_b.hex()} {s_pk.raw.hex()}") == "1"

        # Stateless 5,777B fallback: C signs -> both C and Lean verify!
        sl_buf = ctypes.create_string_buffer(5777)
        sl_len = ctypes.c_size_t(5777)
        assert lib.secp521r1_shrincs_sign(sl_buf, ctypes.byref(sl_len), msg_b, len(msg_b), ctx_b, len(ctx_b), s_sk, None, None) == 1
        assert sl_len.value == 5777
        assert lib.secp521r1_shrincs_verify(msg_b, len(msg_b), sl_buf.raw, 5777, ctx_b, len(ctx_b), s_pk) == 1
        assert oracle.query(f"shrincs_verify {msg_b.hex()} {sl_buf.raw.hex()} {ctx_b.hex()} {s_pk.raw.hex()}") == "1"

        # Hybrid SHRINCS + P-521 PQC leaf: C and Lean agree on valid & tampered!
        p521_sk = rng.randrange(1, N).to_bytes(66, "big")
        kp = ctypes.create_string_buffer(198)
        xpk = ctypes.create_string_buffer(132)
        x66 = ctypes.create_string_buffer(66)
        p521_sig = ctypes.create_string_buffer(132)
        assert lib.secp521r1_keypair_create(ctx, kp, p521_sk) == 1
        assert lib.secp521r1_keypair_xonly_pub(ctx, xpk, None, kp) == 1
        assert lib.secp521r1_xonly_pubkey_serialize(ctx, x66, xpk) == 1
        comb = ctx_b + msg_b
        assert lib.secp521r1_schnorrsig_sign_custom(ctx, p521_sig, comb, len(comb), kp, None) == 1
        assert lib.secp521r1_hybrid_pqc_verify(ctx, s_pk, xpk, msg_b, len(msg_b), ctx_b, len(ctx_b), sl_buf.raw, 5777, p521_sig) == 1
        assert oracle.query(
            f"hybrid_pqc_verify {s_pk.raw.hex()} {x66.raw.hex()} {msg_b.hex()} {ctx_b.hex()} {sl_buf.raw.hex()} {p521_sig.raw[:66].hex()} {p521_sig.raw[66:].hex()}"
        ) == "1"
    print("[PASS] diff-fuzz SHA-256, SHRINCS (UXMSS/BXMSS/SLH-DSA), & Hybrid PQC: exact match with Lean 4!")

    # 13. Bech32m & P2MR bc1z/tb1z/bcrt1z addresses (C vs Lean)
    bech32_charset = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
    for i in range(40):
        hrp = rng.choice(["a", "bc", "tb", "bcrt", "p521", "sp"])
        d5_len = 0 if i == 0 else rng.randrange(1, 60)
        d5 = bytes(rng.randrange(0, 32) for _ in range(d5_len))
        out_buf = ctypes.create_string_buffer(256)
        out_len = ctypes.c_size_t(256)
        assert lib.secp521r1_bech32m_encode(out_buf, ctypes.byref(out_len), hrp.encode("ascii"), d5, d5_len) == 1
        c_str = out_buf.value.decode("ascii")
        assert len(c_str) == out_len.value
        d5_arg = "-" if d5_len == 0 else d5.hex()
        lean_str = oracle.query(f"bech32m_encode {hrp} {d5_arg}")
        assert c_str == lean_str, f"bech32m_encode mismatch: C={c_str} Lean={lean_str}"

        # Decode lowercase and uppercase
        for cand in (c_str, c_str.upper()):
            hrp_out = ctypes.create_string_buffer(96)
            hrp_len = ctypes.c_size_t(96)
            dec_d5 = ctypes.create_string_buffer(128)
            dec_len = ctypes.c_size_t(128)
            assert lib.secp521r1_bech32m_decode(hrp_out, ctypes.byref(hrp_len), dec_d5, ctypes.byref(dec_len), cand.encode("ascii")) == 1
            assert hrp_out.value.decode("ascii") == hrp and hrp_len.value == len(hrp)
            assert dec_d5.raw[:dec_len.value] == d5
            assert oracle.query(f"bech32m_decode {cand}") == f"{hrp} {d5_arg}"

        # Single-symbol mutation in data/checksum must be rejected by both C and Lean
        sep = c_str.rfind("1")
        pos = rng.randrange(sep + 1, len(c_str))
        alt = bech32_charset[(bech32_charset.index(c_str[pos]) + rng.randrange(1, 32)) % 32]
        bad = c_str[:pos] + alt + c_str[pos + 1:]
        hrp_out = ctypes.create_string_buffer(96)
        hrp_len = ctypes.c_size_t(96)
        dec_d5 = ctypes.create_string_buffer(128)
        dec_len = ctypes.c_size_t(128)
        assert lib.secp521r1_bech32m_decode(hrp_out, ctypes.byref(hrp_len), dec_d5, ctypes.byref(dec_len), bad.encode("ascii")) == 0
        assert oracle.query(f"bech32m_decode {bad}") == "err"

    for hrp in ("bc", "tb", "bcrt"):
        for _ in range(15):
            root32 = rng.randbytes(32)
            addr_buf = ctypes.create_string_buffer(91)
            addr_len = ctypes.c_size_t(91)
            assert lib.secp521r1_p2mr_address_encode(addr_buf, ctypes.byref(addr_len), hrp.encode("ascii"), root32) == 1
            c_addr = addr_buf.value.decode("ascii")
            assert len(c_addr) == addr_len.value == len(hrp) + 60
            assert c_addr.startswith(f"{hrp}1z")
            lean_addr = oracle.query(f"p2mr_addr_encode {hrp} {root32.hex()}")
            assert c_addr == lean_addr, f"p2mr_addr mismatch: C={c_addr} Lean={lean_addr}"

            for cand in (c_addr, c_addr.upper()):
                dec_root = ctypes.create_string_buffer(32)
                assert lib.secp521r1_p2mr_address_decode(dec_root, hrp.encode("ascii"), cand.encode("ascii")) == 1
                assert dec_root.raw == root32
                assert oracle.query(f"p2mr_addr_decode {hrp} {cand}") == root32.hex()

            # Wrong HRP rejected by both
            wrong_hrp = "tb" if hrp != "tb" else "bc"
            dec_root = ctypes.create_string_buffer(32)
            assert lib.secp521r1_p2mr_address_decode(dec_root, wrong_hrp.encode("ascii"), c_addr.encode("ascii")) == 0
            assert oracle.query(f"p2mr_addr_decode {wrong_hrp} {c_addr}") == "err"
    print("[PASS] diff-fuzz Bech32m & P2MR bc1z/tb1z/bcrt1z addresses: exact match with Lean 4!")

    # 14. Base58Check & P-521 BIP-32 xprv5/xpub5/tprv5/tpub5 (C vs Lean)
    b58_alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    b58_payloads = [b"", b"\x00", b"\x00\x00\x00", b"\x00\x00\x01", b"\xff" * 32] + [
        (b"\x00" * rng.randrange(0, 4)) + rng.randbytes(rng.randrange(1, 160)) for _ in range(35)
    ]
    for pl in b58_payloads:
        enc_buf = ctypes.create_string_buffer(400)
        enc_len = ctypes.c_size_t(400)
        assert lib.secp521r1_base58check_encode(enc_buf, ctypes.byref(enc_len), pl, len(pl)) == 1
        c_b58 = enc_buf.value.decode("ascii")
        assert len(c_b58) == enc_len.value
        pl_arg = "-" if len(pl) == 0 else pl.hex()
        lean_b58 = oracle.query(f"base58check_encode {pl_arg}")
        assert c_b58 == lean_b58, f"base58check_encode mismatch: C={c_b58} Lean={lean_b58}"

        dec_buf = ctypes.create_string_buffer(256)
        dec_len = ctypes.c_size_t(256)
        assert lib.secp521r1_base58check_decode(dec_buf, ctypes.byref(dec_len), c_b58.encode("ascii")) == 1
        assert dec_buf.raw[:dec_len.value] == pl
        assert oracle.query(f"base58check_decode {c_b58}") == pl_arg

        # Single-char tamper rejected by both
        pos = rng.randrange(0, len(c_b58))
        alt = b58_alphabet[(b58_alphabet.index(c_b58[pos]) + rng.randrange(1, 58)) % 58]
        bad = c_b58[:pos] + alt + c_b58[pos + 1:]
        dec_len = ctypes.c_size_t(256)
        assert lib.secp521r1_base58check_decode(dec_buf, ctypes.byref(dec_len), bad.encode("ascii")) == 0
        assert oracle.query(f"base58check_decode {bad}") == "err"

    BIP32_VERS = [
        (0x98F620D7, 0x98F6AF7E, "xprv5", "xpub5"),
        (0x8E005C3A, 0x8E00EAE1, "tprv5", "tpub5"),
    ]
    for _ in range(12):
        seed_b = rng.randbytes(32)
        cur_prv = Bip32Xprv()
        assert lib.secp521r1_bip32_master(ctx, ctypes.byref(cur_prv), seed_b, len(seed_b)) == 1
        # Test both master (depth 0) and derived children (hardened & normal)
        for step in range(3):
            if step > 0:
                idx = ((1 << 31) + rng.randrange(0, 1000)) if step == 1 else rng.randrange(0, 1000)
                assert lib.secp521r1_bip32_ckd_priv(ctx, ctypes.byref(cur_prv), ctypes.byref(cur_prv), idx) == 1
            cur_pub = Bip32Xpub()
            assert lib.secp521r1_bip32_neuter(ctx, ctypes.byref(cur_pub), ctypes.byref(cur_prv)) == 1
            pub_buf = ctypes.create_string_buffer(bytes(cur_pub.pubkey), 132)
            px_hex, py_hex = pubkey_xy_hex(lib, ctx, pub_buf)

            ver_prv, ver_pub, pfx_prv, pfx_pub = rng.choice(BIP32_VERS)
            fp_hex = bytes(cur_prv.parent_fp).hex()
            cc_hex = bytes(cur_prv.chain_code).hex()
            sk_hex = bytes(cur_prv.key).hex()

            # xprv serialize & parse
            s_buf = ctypes.create_string_buffer(204)
            s_len = ctypes.c_size_t(204)
            assert lib.secp521r1_bip32_xprv_serialize(ctx, s_buf, ctypes.byref(s_len), ctypes.byref(cur_prv), ver_prv) == 1
            c_xprv = s_buf.value.decode("ascii")
            assert len(c_xprv) == s_len.value == 202 and c_xprv.startswith(pfx_prv)
            lean_xprv = oracle.query(f"bip32_xprv_encode {ver_prv:08x} {cur_prv.depth} {fp_hex} {cur_prv.child_num} {cc_hex} {sk_hex}")
            assert c_xprv == lean_xprv, f"xprv mismatch: C={c_xprv} Lean={lean_xprv}"

            parsed_prv = Bip32Xprv()
            parsed_ver = ctypes.c_uint32(0)
            assert lib.secp521r1_bip32_xprv_parse(ctx, ctypes.byref(parsed_prv), ctypes.byref(parsed_ver), c_xprv.encode("ascii")) == 1
            assert parsed_ver.value == ver_prv and bytes(parsed_prv.key) == bytes(cur_prv.key)
            assert oracle.query(f"bip32_xprv_decode {c_xprv}") == f"{ver_prv:08x} {cur_prv.depth} {fp_hex} {cur_prv.child_num} {cc_hex} {sk_hex}"

            # xpub serialize & parse
            s_len = ctypes.c_size_t(204)
            assert lib.secp521r1_bip32_xpub_serialize(ctx, s_buf, ctypes.byref(s_len), ctypes.byref(cur_pub), ver_pub) == 1
            c_xpub = s_buf.value.decode("ascii")
            assert len(c_xpub) == s_len.value == 202 and c_xpub.startswith(pfx_pub)
            lean_xpub = oracle.query(f"bip32_xpub_encode {ver_pub:08x} {cur_pub.depth} {fp_hex} {cur_pub.child_num} {cc_hex} {px_hex} {py_hex}")
            assert c_xpub == lean_xpub, f"xpub mismatch: C={c_xpub} Lean={lean_xpub}"

            parsed_pub = Bip32Xpub()
            assert lib.secp521r1_bip32_xpub_parse(ctx, ctypes.byref(parsed_pub), ctypes.byref(parsed_ver), c_xpub.encode("ascii")) == 1
            assert parsed_ver.value == ver_pub and bytes(parsed_pub.chain_code) == bytes(cur_pub.chain_code)
            assert oracle.query(f"bip32_xpub_decode {c_xpub}") == f"{ver_pub:08x} {cur_pub.depth} {fp_hex} {cur_pub.child_num} {cc_hex} {px_hex} {py_hex}"

            # Cross-type rejection on both C and Lean
            assert lib.secp521r1_bip32_xprv_parse(ctx, ctypes.byref(parsed_prv), None, c_xpub.encode("ascii")) == 0
            assert oracle.query(f"bip32_xprv_decode {c_xpub}") == "err"
            assert lib.secp521r1_bip32_xpub_parse(ctx, ctypes.byref(parsed_pub), None, c_xprv.encode("ascii")) == 0
            assert oracle.query(f"bip32_xpub_decode {c_xprv}") == "err"
    print("[PASS] diff-fuzz Base58Check & P-521 BIP-32 xprv5/xpub5/tprv5/tpub5: exact match with Lean 4!")

    oracle.close()
    lib.secp521r1_context_destroy(ctx)
    print(f"ALL 10-MODULE DIFFERENTIAL FUZZ CHECKS PASSED (seed={seed})!")


if __name__ == "__main__":
    main()
