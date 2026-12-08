#!/usr/bin/env python3
"""Independent cross-verification of libsecp521r1 against pure Python and OpenSSL."""

import ctypes
import hashlib
import hmac
import os
import platform
import secrets
import subprocess
import sys
import tempfile

# NIST P-521 (secp521r1) parameters
P = (1 << 521) - 1
A = P - 3
B = 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
N = 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
GX = 0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66
GY = 0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650
G = (GX, GY)

SECP521R1_CONTEXT_SIGN = (1 << 0) | (1 << 9)
SECP521R1_CONTEXT_VERIFY = (1 << 0) | (1 << 8)
SECP521R1_EC_COMPRESSED = (1 << 1) | (1 << 8)
SECP521R1_EC_UNCOMPRESSED = (1 << 1)


def pt_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 - 3) * pow(2 * y1, P - 2, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, P - 2, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def pt_mul(k, pt=G):
    k %= N
    r = None
    addend = pt
    while k:
        if k & 1:
            r = pt_add(r, addend)
        addend = pt_add(addend, addend)
        k >>= 1
    return r


def tagged_sha512(tag: bytes, msg: bytes) -> bytes:
    th = hashlib.sha512(tag).digest()
    return hashlib.sha512(th + th + msg).digest()


def load_lib():
    ext = "dylib" if platform.system() == "Darwin" else "so"
    path = os.path.join(os.path.dirname(__file__), "..", "build", f"libsecp521r1.{ext}")
    lib = ctypes.CDLL(path)
    lib.secp521r1_context_create.argtypes = [ctypes.c_uint]
    lib.secp521r1_context_create.restype = ctypes.c_void_p
    lib.secp521r1_context_destroy.argtypes = [ctypes.c_void_p]
    lib.secp521r1_ec_pubkey_create.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    lib.secp521r1_ec_pubkey_serialize.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_size_t), ctypes.c_char_p, ctypes.c_uint]
    lib.secp521r1_ec_pubkey_parse.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t]
    lib.secp521r1_ecdsa_sign.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_void_p, ctypes.c_void_p]
    lib.secp521r1_ecdsa_verify.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p]
    lib.secp521r1_ecdsa_signature_serialize_compact.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    lib.secp521r1_ecdsa_signature_serialize_der.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_size_t), ctypes.c_char_p]
    lib.secp521r1_ecdsa_signature_parse_der.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t]
    lib.secp521r1_ecdsa_signature_normalize.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    lib.secp521r1_ecdh.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_void_p, ctypes.c_void_p]
    lib.secp521r1_keypair_create.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    lib.secp521r1_keypair_xonly_pub.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_int), ctypes.c_char_p]
    lib.secp521r1_xonly_pubkey_serialize.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    lib.secp521r1_schnorrsig_sign64.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p]
    lib.secp521r1_schnorrsig_verify.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p]
    lib.secp521r1_sha256_hash.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t]
    lib.secp521r1_hmac_sha256_mac.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_size_t]
    return lib


def make_spki_p521(uncompressed_133: bytes) -> bytes:
    """Wrap a 133-byte uncompressed P-521 pubkey into ASN.1 DER SubjectPublicKeyInfo."""
    # AlgorithmIdentifier: ecPublicKey (1.2.840.10045.2.1) + secp521r1 (1.3.132.0.35)
    alg_id = bytes.fromhex("301006072a8648ce3d020106052b81040023")
    bit_string = b"\x03\x81\x86\x00" + uncompressed_133  # 134 bytes = 0x86
    inner = alg_id + bit_string  # 18 + 138 = 156 = 0x9c
    return b"\x30\x81" + bytes([len(inner)]) + inner


def main():
    lib = load_lib()
    ctx = lib.secp521r1_context_create(SECP521R1_CONTEXT_SIGN | SECP521R1_CONTEXT_VERIFY)
    assert ctx

    # 1. Cross-verify RFC 6979 Appendix A.2.7 (ECDSA P-521 + SHA-512, "sample")
    x_a27 = 0x0FAD06DAA62BA3B25D2FB40133DA757205DE67F5BB0018FEE8C86E1B68C7E75CAA896EB32F1F47C70855836A6D16FCC1466F6D8FBEC67DB89EC0C08B0E996B83538
    sk_a27 = x_a27.to_bytes(66, "big")
    h_sample = hashlib.sha512(b"sample").digest()
    expected_r = 0x00C328FAFCBD79DD77850370C46325D987CB525569FB63C5D3BC53950E6D4C5F174E25A1EE9017B5D450606ADD152B534931D7D4E8455CC91F9B15BF05EC36E377FA
    expected_s_rfc = 0x00617CCE7CF5064806C467F678D3B4080D6F1CC50AF26CA209417308281B68AF282623EAA63E5B5C0723D8B8C37FF0777B1A20F8CCB1DCCC43997F1EE0E44DA4A67A
    expected_s_low = N - expected_s_rfc if expected_s_rfc > N // 2 else expected_s_rfc

    sig = ctypes.create_string_buffer(132)
    assert lib.secp521r1_ecdsa_sign(ctx, sig, h_sample, sk_a27, None, None) == 1
    compact = ctypes.create_string_buffer(132)
    assert lib.secp521r1_ecdsa_signature_serialize_compact(ctx, compact, sig) == 1
    got_r = int.from_bytes(compact.raw[:66], "big")
    got_s = int.from_bytes(compact.raw[66:], "big")
    assert got_r == expected_r, f"RFC 6979 A.2.7 r mismatch: {hex(got_r)} != {hex(expected_r)}"
    assert got_s == expected_s_low, f"RFC 6979 A.2.7 low-S mismatch: {hex(got_s)} != {hex(expected_s_low)}"
    print("[PASS] RFC 6979 Appendix A.2.7 (P-521 + SHA-512, 'sample') exact match!")

    # 2. Cross-verify pubkey generation & ECDH against pure Python P-521
    d1 = 1 + secrets.randbelow(N - 1)
    d2 = 1 + secrets.randbelow(N - 1)
    sk1 = d1.to_bytes(66, "big")
    sk2 = d2.to_bytes(66, "big")
    pk1 = ctypes.create_string_buffer(132)
    pk2 = ctypes.create_string_buffer(132)
    assert lib.secp521r1_ec_pubkey_create(ctx, pk1, sk1) == 1
    assert lib.secp521r1_ec_pubkey_create(ctx, pk2, sk2) == 1

    uncomp1 = ctypes.create_string_buffer(133)
    ulen = ctypes.c_size_t(133)
    assert lib.secp521r1_ec_pubkey_serialize(ctx, uncomp1, ctypes.byref(ulen), pk1, SECP521R1_EC_UNCOMPRESSED) == 1
    py_q1 = pt_mul(d1)
    assert uncomp1.raw == b"\x04" + py_q1[0].to_bytes(66, "big") + py_q1[1].to_bytes(66, "big")

    ecdh_out = ctypes.create_string_buffer(64)
    assert lib.secp521r1_ecdh(ctx, ecdh_out, pk2, sk1, None, None) == 1
    py_shared = pt_mul(d1 * d2)
    py_ecdh = hashlib.sha512(bytes([0x02 | (py_shared[1] & 1)]) + py_shared[0].to_bytes(66, "big")).digest()
    assert ecdh_out.raw == py_ecdh
    print("[PASS] Pubkey & ECDH exact match against pure Python P-521!")

    # 3. Cross-verify Schnorr signature against pure Python BIP-340-analog verifier
    kp1 = ctypes.create_string_buffer(198)
    xpk1 = ctypes.create_string_buffer(132)
    xpk1_bytes = ctypes.create_string_buffer(66)
    assert lib.secp521r1_keypair_create(ctx, kp1, sk1) == 1
    assert lib.secp521r1_keypair_xonly_pub(ctx, xpk1, None, kp1) == 1
    assert lib.secp521r1_xonly_pubkey_serialize(ctx, xpk1_bytes, xpk1) == 1
    msg64 = secrets.token_bytes(64)
    aux64 = secrets.token_bytes(64)
    schnorr_sig = ctypes.create_string_buffer(132)
    assert lib.secp521r1_schnorrsig_sign64(ctx, schnorr_sig, msg64, kp1, aux64) == 1
    rx = int.from_bytes(schnorr_sig.raw[:66], "big")
    s_val = int.from_bytes(schnorr_sig.raw[66:], "big")
    e_val = int.from_bytes(tagged_sha512(b"BIP0340/challenge", schnorr_sig.raw[:66] + xpk1_bytes.raw + msg64), "big") % N
    px_pt = (py_q1[0], py_q1[1] if py_q1[1] % 2 == 0 else P - py_q1[1])
    R_chk = pt_add(pt_mul(s_val, G), pt_mul((N - e_val) % N, px_pt))
    assert R_chk is not None and R_chk[1] % 2 == 0 and R_chk[0] == rx
    print("[PASS] Schnorr signature verified by independent Python P-521 verifier!")

    # 4. Bidirectional OpenSSL P-521 ECDSA DER cross-verification
    with tempfile.TemporaryDirectory() as tmp:
        # 4a: C signs -> OpenSSL verifies
        msg_raw = b"Bitcoin P-521 cryptography upgrade cross-verification payload"
        msg_hash = hashlib.sha512(msg_raw).digest()
        sig_c = ctypes.create_string_buffer(132)
        assert lib.secp521r1_ecdsa_sign(ctx, sig_c, msg_hash, sk1, None, None) == 1
        der_buf = ctypes.create_string_buffer(139)
        der_len = ctypes.c_size_t(139)
        assert lib.secp521r1_ecdsa_signature_serialize_der(ctx, der_buf, ctypes.byref(der_len), sig_c) == 1

        msg_path = os.path.join(tmp, "msg.bin")
        sig_path = os.path.join(tmp, "sig.der")
        pub_der_path = os.path.join(tmp, "pub.der")
        with open(msg_path, "wb") as f:
            f.write(msg_raw)
        with open(sig_path, "wb") as f:
            f.write(der_buf.raw[:der_len.value])
        with open(pub_der_path, "wb") as f:
            f.write(make_spki_p521(uncomp1.raw))

        res = subprocess.run(
            ["openssl", "dgst", "-sha512", "-verify", pub_der_path, "-keyform", "DER", "-signature", sig_path, msg_path],
            capture_output=True, text=True, check=False
        )
        assert res.returncode == 0, f"OpenSSL failed to verify libsecp521r1 signature: {res.stderr}"

        # 4b: OpenSSL generates key & signs -> C verifies
        ossl_key = os.path.join(tmp, "ossl_key.pem")
        ossl_pub = os.path.join(tmp, "ossl_pub.der")
        ossl_sig = os.path.join(tmp, "ossl_sig.der")
        subprocess.run(["openssl", "ecparam", "-name", "secp521r1", "-genkey", "-noout", "-out", ossl_key], check=True)
        subprocess.run(["openssl", "pkey", "-in", ossl_key, "-pubout", "-outform", "DER", "-out", ossl_pub], check=True)
        subprocess.run(["openssl", "dgst", "-sha512", "-sign", ossl_key, "-out", ossl_sig, msg_path], check=True)

        with open(ossl_pub, "rb") as f:
            spki = f.read()
        ossl_uncomp = spki[-133:]
        assert ossl_uncomp[0] == 0x04
        ossl_pk = ctypes.create_string_buffer(132)
        assert lib.secp521r1_ec_pubkey_parse(ctx, ossl_pk, ossl_uncomp, 133) == 1

        with open(ossl_sig, "rb") as f:
            ossl_der = f.read()
        sig_parsed = ctypes.create_string_buffer(132)
        sig_norm = ctypes.create_string_buffer(132)
        assert lib.secp521r1_ecdsa_signature_parse_der(ctx, sig_parsed, ossl_der, len(ossl_der)) == 1
        lib.secp521r1_ecdsa_signature_normalize(ctx, sig_norm, sig_parsed)
        assert lib.secp521r1_ecdsa_verify(ctx, sig_norm, msg_hash, ossl_pk) == 1
        print("[PASS] Bidirectional OpenSSL P-521 ECDSA DER cross-verification!")

    # 5. SHA-256 & HMAC-SHA-256 vs Python stdlib hashlib/hmac
    for msg in [b"", b"abc", b"a" * 64, b"b" * 130]:
        out32 = ctypes.create_string_buffer(32)
        assert lib.secp521r1_sha256_hash(out32, msg, len(msg)) == 1
        assert out32.raw == hashlib.sha256(msg).digest()
        for key in [b"Jefe", b"\x0b" * 20, b"\xaa" * 80]:
            assert lib.secp521r1_hmac_sha256_mac(out32, key, len(key), msg, len(msg)) == 1
            assert out32.raw == hmac.new(key, msg, hashlib.sha256).digest()
    print("[PASS] SHA-256 & HMAC-SHA-256 cross-verified against Python hashlib/hmac!")

    lib.secp521r1_context_destroy(ctx)
    print("ALL CROSS-VERIFICATION CHECKS PASSED!")


if __name__ == "__main__":
    main()
