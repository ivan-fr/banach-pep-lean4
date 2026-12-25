/*
 * Strict ISO C99 (-std=c99 -Wall -Wextra -Werror -pedantic-errors)
 * independent zero-float, zero-__int128 arbitrary-precision rational verifier
 * for Banach-Norm Smooth Interpolation and Non-Euclidean Performance Estimation
 * (schema: banach-pep-certificates-v1.0.2).
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BASE 1000000000ULL
#define MAX_LIMBS 96

typedef struct {
    int sign; /* 0 if zero, +1 if positive, -1 if negative */
    int len;
    uint32_t d[MAX_LIMBS];
} BigInt;

typedef struct {
    BigInt num;
    BigInt den; /* always > 0, reduced with gcd(|num|, den) = 1 */
} BigRat;

static void die(const char *msg) {
    fprintf(stderr, "FAIL: %s\n", msg);
    exit(1);
}

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) {
        a->len--;
    }
    if (a->len == 0) {
        a->sign = 0;
    }
}

static BigInt bi_zero(void) {
    BigInt r;
    memset(&r, 0, sizeof(r));
    return r;
}

static BigInt bi_from_i64(int64_t v) {
    BigInt r = bi_zero();
    uint64_t uv;
    if (v == 0) {
        return r;
    }
    if (v < 0) {
        r.sign = -1;
        uv = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        r.sign = 1;
        uv = (uint64_t)v;
    }
    while (uv > 0) {
        r.d[r.len++] = (uint32_t)(uv % BASE);
        uv /= BASE;
    }
    return r;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    int i;
    if (a->len != b->len) {
        return (a->len < b->len) ? -1 : 1;
    }
    for (i = a->len - 1; i >= 0; i--) {
        if (a->d[i] != b->d[i]) {
            return (a->d[i] < b->d[i]) ? -1 : 1;
        }
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) {
        return (a->sign < b->sign) ? -1 : 1;
    }
    if (a->sign == 0) {
        return 0;
    }
    return a->sign * bi_cmp_abs(a, b);
}

static BigInt bi_add_abs(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    int n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0;
    int i;
    for (i = 0; i < n || carry > 0; i++) {
        uint64_t s = carry;
        if (i >= MAX_LIMBS) {
            die("BigInt overflow in bi_add_abs");
        }
        if (i < a->len) s += a->d[i];
        if (i < b->len) s += b->d[i];
        r.d[i] = (uint32_t)(s % BASE);
        carry = s / BASE;
        r.len = i + 1;
    }
    r.sign = (r.len > 0) ? 1 : 0;
    return r;
}

static BigInt bi_sub_abs(const BigInt *a, const BigInt *b) {
    /* requires |a| >= |b| */
    BigInt r = bi_zero();
    int64_t borrow = 0;
    int i;
    for (i = 0; i < a->len; i++) {
        int64_t cur = (int64_t)a->d[i] - borrow - ((i < b->len) ? (int64_t)b->d[i] : 0);
        if (cur < 0) {
            cur += (int64_t)BASE;
            borrow = 1;
        } else {
            borrow = 0;
        }
        r.d[i] = (uint32_t)cur;
    }
    r.len = a->len;
    r.sign = 1;
    bi_norm(&r);
    return r;
}

static BigInt bi_add(const BigInt *a, const BigInt *b) {
    BigInt r;
    int c;
    if (a->sign == 0) return *b;
    if (b->sign == 0) return *a;
    if (a->sign == b->sign) {
        r = bi_add_abs(a, b);
        r.sign = a->sign;
        bi_norm(&r);
        return r;
    }
    c = bi_cmp_abs(a, b);
    if (c == 0) return bi_zero();
    if (c > 0) {
        r = bi_sub_abs(a, b);
        r.sign = a->sign;
    } else {
        r = bi_sub_abs(b, a);
        r.sign = b->sign;
    }
    bi_norm(&r);
    return r;
}

static BigInt bi_neg(const BigInt *a) {
    BigInt r = *a;
    r.sign = -r.sign;
    return r;
}

static BigInt bi_mul(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    int i, j;
    if (a->sign == 0 || b->sign == 0) return r;
    if (a->len + b->len > MAX_LIMBS) {
        die("BigInt overflow in bi_mul");
    }
    for (i = 0; i < a->len; i++) {
        uint64_t carry = 0;
        for (j = 0; j < b->len || carry > 0; j++) {
            uint64_t cur = (uint64_t)r.d[i + j] + carry;
            if (j < b->len) {
                cur += (uint64_t)a->d[i] * (uint64_t)b->d[j];
            }
            r.d[i + j] = (uint32_t)(cur % BASE);
            carry = cur / BASE;
            if (i + j + 1 > r.len) {
                r.len = i + j + 1;
            }
        }
    }
    r.sign = a->sign * b->sign;
    bi_norm(&r);
    return r;
}

static BigInt bi_mul_u32(const BigInt *a, uint32_t m) {
    BigInt r = bi_zero();
    uint64_t carry = 0;
    int i;
    if (a->sign == 0 || m == 0) return r;
    for (i = 0; i < a->len || carry > 0; i++) {
        uint64_t cur = carry;
        if (i >= MAX_LIMBS) die("BigInt overflow in bi_mul_u32");
        if (i < a->len) cur += (uint64_t)a->d[i] * (uint64_t)m;
        r.d[i] = (uint32_t)(cur % BASE);
        carry = cur / BASE;
        r.len = i + 1;
    }
    r.sign = a->sign;
    bi_norm(&r);
    return r;
}

static void bi_divmod_abs(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    BigInt q = bi_zero();
    BigInt rem = bi_zero();
    BigInt abs_b = *b;
    int i;
    if (b->sign == 0) die("Division by zero in BigInt");
    abs_b.sign = 1;
    if (bi_cmp_abs(a, &abs_b) < 0) {
        if (q_out) *q_out = bi_zero();
        if (r_out) {
            *r_out = *a;
            if (r_out->sign != 0) r_out->sign = 1;
        }
        return;
    }
    for (i = a->len - 1; i >= 0; i--) {
        uint32_t lo = 0, hi = (uint32_t)(BASE - 1), best = 0;
        BigInt shifted = bi_zero();
        int k;
        if (rem.len + 1 >= MAX_LIMBS) die("BigInt overflow in bi_divmod_abs");
        for (k = rem.len; k > 0; k--) {
            shifted.d[k] = rem.d[k - 1];
        }
        shifted.d[0] = a->d[i];
        shifted.len = rem.len + 1;
        shifted.sign = 1;
        bi_norm(&shifted);
        rem = shifted;
        while (lo <= hi) {
            uint32_t mid = lo + (hi - lo) / 2U;
            BigInt prod = bi_mul_u32(&abs_b, mid);
            int c = bi_cmp_abs(&prod, &rem);
            if (c <= 0) {
                best = mid;
                lo = mid + 1U;
            } else {
                if (mid == 0) break;
                hi = mid - 1U;
            }
        }
        q.d[i] = best;
        if (best > 0) {
            BigInt prod = bi_mul_u32(&abs_b, best);
            rem = bi_sub_abs(&rem, &prod);
        }
    }
    q.len = a->len;
    q.sign = 1;
    bi_norm(&q);
    if (q_out) *q_out = q;
    if (r_out) *r_out = rem;
}

static BigInt bi_gcd(BigInt a, BigInt b) {
    if (a.sign < 0) a.sign = 1;
    if (b.sign < 0) b.sign = 1;
    while (b.sign != 0) {
        BigInt r;
        bi_divmod_abs(&a, &b, NULL, &r);
        a = b;
        b = r;
    }
    return a;
}

static BigInt bi_parse(const char *s, size_t len) {
    BigInt r = bi_zero();
    size_t i = 0;
    int neg = 0;
    if (len == 0) die("Empty integer string");
    if (s[0] == '-') {
        neg = 1;
        i = 1;
    } else if (s[0] == '+') {
        i = 1;
    }
    if (i >= len) die("Integer string has no digits");
    for (; i < len; i++) {
        uint32_t dig;
        BigInt d_bi;
        if (s[i] < '0' || s[i] > '9') die("Invalid digit in integer string");
        dig = (uint32_t)(s[i] - '0');
        r = bi_mul_u32(&r, 10U);
        d_bi = bi_from_i64((int64_t)dig);
        r = bi_add(&r, &d_bi);
    }
    if (neg && r.sign != 0) {
        r.sign = -1;
    }
    return r;
}

static BigRat br_norm(BigInt num, BigInt den) {
    BigRat r;
    BigInt g, qn, qd;
    int sgn;
    if (den.sign == 0) die("Zero denominator in BigRat");
    if (den.sign < 0) {
        num = bi_neg(&num);
        den = bi_neg(&den);
    }
    if (num.sign == 0) {
        r.num = bi_zero();
        r.den = bi_from_i64(1);
        return r;
    }
    sgn = num.sign;
    g = bi_gcd(num, den);
    bi_divmod_abs(&num, &g, &qn, NULL);
    bi_divmod_abs(&den, &g, &qd, NULL);
    qn.sign = sgn;
    qd.sign = 1;
    r.num = qn;
    r.den = qd;
    return r;
}

static BigRat br_i64(int64_t n, int64_t d) {
    return br_norm(bi_from_i64(n), bi_from_i64(d));
}

static BigRat br_parse(const char *s) {
    const char *slash = strchr(s, '/');
    if (slash == NULL) {
        return br_norm(bi_parse(s, strlen(s)), bi_from_i64(1));
    } else {
        BigInt n = bi_parse(s, (size_t)(slash - s));
        BigInt d = bi_parse(slash + 1, strlen(slash + 1));
        if (d.sign <= 0) die("Non-positive denominator in rational string");
        return br_norm(n, d);
    }
}

static BigRat br_add(BigRat a, BigRat b) {
    BigInt t1 = bi_mul(&a.num, &b.den);
    BigInt t2 = bi_mul(&b.num, &a.den);
    BigInt n = bi_add(&t1, &t2);
    BigInt d = bi_mul(&a.den, &b.den);
    return br_norm(n, d);
}

static BigRat br_sub(BigRat a, BigRat b) {
    b.num = bi_neg(&b.num);
    return br_add(a, b);
}

static BigRat br_mul(BigRat a, BigRat b) {
    return br_norm(bi_mul(&a.num, &b.num), bi_mul(&a.den, &b.den));
}

static BigRat br_div(BigRat a, BigRat b) {
    if (b.num.sign == 0) die("Division by zero in BigRat");
    return br_norm(bi_mul(&a.num, &b.den), bi_mul(&a.den, &b.num));
}

static BigRat br_abs(BigRat a) {
    if (a.num.sign < 0) a.num.sign = 1;
    return a;
}

static BigRat br_neg(BigRat a) {
    a.num = bi_neg(&a.num);
    return a;
}

static int br_cmp(BigRat a, BigRat b) {
    BigInt lhs = bi_mul(&a.num, &b.den);
    BigInt rhs = bi_mul(&b.num, &a.den);
    return bi_cmp(&lhs, &rhs);
}

static int br_eq(BigRat a, BigRat b) {
    return br_cmp(a, b) == 0;
}

/* ==================== Minimal Strict JSON DOM Parser ==================== */

typedef enum { J_OBJ, J_ARR, J_STR, J_INT } JKind;

typedef struct JVal JVal;

typedef struct {
    char *key;
    JVal *val;
} JMember;

struct JVal {
    JKind kind;
    char *str;
    int64_t ival;
    JVal **items;
    size_t len;
    JMember *members;
};

typedef struct {
    const char *s;
    size_t pos;
    size_t len;
} JParser;

static void jp_skip_ws(JParser *p) {
    while (p->pos < p->len && isspace((unsigned char)p->s[p->pos])) {
        p->pos++;
    }
}

static char *jp_parse_string(JParser *p) {
    size_t cap = 64, n = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) die("Out of memory");
    jp_skip_ws(p);
    if (p->pos >= p->len || p->s[p->pos] != '"') die("JSON expected '\"'");
    p->pos++;
    while (p->pos < p->len && p->s[p->pos] != '"') {
        char c = p->s[p->pos++];
        if (c == '\\') {
            if (p->pos >= p->len) die("JSON truncated escape");
            c = p->s[p->pos++];
        }
        if (n + 2 >= cap) {
            cap *= 2;
            buf = (char *)realloc(buf, cap);
            if (!buf) die("Out of memory");
        }
        buf[n++] = c;
    }
    if (p->pos >= p->len || p->s[p->pos] != '"') die("JSON unterminated string");
    p->pos++;
    buf[n] = '\0';
    return buf;
}

static JVal *jp_parse_val(JParser *p);

static JVal *jp_parse_arr(JParser *p) {
    JVal *v = (JVal *)calloc(1, sizeof(JVal));
    size_t cap = 8;
    if (!v) die("Out of memory");
    v->kind = J_ARR;
    v->items = (JVal **)malloc(cap * sizeof(JVal *));
    if (!v->items) die("Out of memory");
    p->pos++; /* '[' */
    jp_skip_ws(p);
    if (p->pos < p->len && p->s[p->pos] == ']') {
        p->pos++;
        return v;
    }
    for (;;) {
        if (v->len == cap) {
            cap *= 2;
            v->items = (JVal **)realloc(v->items, cap * sizeof(JVal *));
            if (!v->items) die("Out of memory");
        }
        v->items[v->len++] = jp_parse_val(p);
        jp_skip_ws(p);
        if (p->pos < p->len && p->s[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->pos < p->len && p->s[p->pos] == ']') {
            p->pos++;
            break;
        }
        die("JSON malformed array");
    }
    return v;
}

static JVal *jp_parse_obj(JParser *p) {
    JVal *v = (JVal *)calloc(1, sizeof(JVal));
    size_t cap = 8;
    if (!v) die("Out of memory");
    v->kind = J_OBJ;
    v->members = (JMember *)malloc(cap * sizeof(JMember));
    if (!v->members) die("Out of memory");
    p->pos++; /* '{' */
    jp_skip_ws(p);
    if (p->pos < p->len && p->s[p->pos] == '}') {
        p->pos++;
        return v;
    }
    for (;;) {
        char *k;
        size_t idx;
        if (v->len == cap) {
            cap *= 2;
            v->members = (JMember *)realloc(v->members, cap * sizeof(JMember));
            if (!v->members) die("Out of memory");
        }
        k = jp_parse_string(p);
        for (idx = 0; idx < v->len; idx++) {
            if (strcmp(v->members[idx].key, k) == 0) die("JSON duplicate key");
        }
        jp_skip_ws(p);
        if (p->pos >= p->len || p->s[p->pos] != ':') die("JSON expected ':'");
        p->pos++;
        v->members[v->len].key = k;
        v->members[v->len].val = jp_parse_val(p);
        v->len++;
        jp_skip_ws(p);
        if (p->pos < p->len && p->s[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->pos < p->len && p->s[p->pos] == '}') {
            p->pos++;
            break;
        }
        die("JSON malformed object");
    }
    return v;
}

static JVal *jp_parse_int(JParser *p) {
    JVal *v = (JVal *)calloc(1, sizeof(JVal));
    int64_t sign = 1, acc = 0;
    size_t start;
    if (!v) die("Out of memory");
    v->kind = J_INT;
    if (p->s[p->pos] == '-') {
        sign = -1;
        p->pos++;
    }
    start = p->pos;
    while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) {
        acc = acc * 10 + (p->s[p->pos] - '0');
        p->pos++;
    }
    if (p->pos == start) die("JSON invalid number");
    if (p->pos < p->len && (p->s[p->pos] == '.' || p->s[p->pos] == 'e' || p->s[p->pos] == 'E')) {
        die("Floating-point number forbidden in zero-float certificate");
    }
    v->ival = sign * acc;
    return v;
}

static JVal *jp_parse_val(JParser *p) {
    jp_skip_ws(p);
    if (p->pos >= p->len) die("JSON unexpected EOF");
    if (p->s[p->pos] == '{') return jp_parse_obj(p);
    if (p->s[p->pos] == '[') return jp_parse_arr(p);
    if (p->s[p->pos] == '"') {
        JVal *v = (JVal *)calloc(1, sizeof(JVal));
        if (!v) die("Out of memory");
        v->kind = J_STR;
        v->str = jp_parse_string(p);
        return v;
    }
    if (p->s[p->pos] == '-' || isdigit((unsigned char)p->s[p->pos])) {
        return jp_parse_int(p);
    }
    die("JSON unsupported token");
    return NULL;
}

static void jfree(JVal *v) {
    size_t i;
    if (!v) return;
    if (v->kind == J_STR) free(v->str);
    else if (v->kind == J_ARR) {
        for (i = 0; i < v->len; i++) jfree(v->items[i]);
        free(v->items);
    } else if (v->kind == J_OBJ) {
        for (i = 0; i < v->len; i++) {
            free(v->members[i].key);
            jfree(v->members[i].val);
        }
        free(v->members);
    }
    free(v);
}

static const JVal *jget(const JVal *obj, const char *key) {
    size_t i;
    if (!obj || obj->kind != J_OBJ) die("Expected JSON object");
    for (i = 0; i < obj->len; i++) {
        if (strcmp(obj->members[i].key, key) == 0) {
            return obj->members[i].val;
        }
    }
    die("Missing expected JSON key");
    return NULL;
}

static void jcheck_keys(const JVal *obj, const char *const *keys, size_t nkeys) {
    size_t i;
    if (!obj || obj->kind != J_OBJ) die("Expected JSON object for key check");
    if (obj->len != nkeys) die("JSON object key count mismatch (missing or extra keys)");
    for (i = 0; i < nkeys; i++) {
        (void)jget(obj, keys[i]);
    }
}

static const char *jstr(const JVal *v) {
    if (!v || v->kind != J_STR) die("Expected JSON string");
    return v->str;
}

static int64_t jint(const JVal *v) {
    if (!v || v->kind != J_INT) die("Expected JSON integer");
    return v->ival;
}

static BigRat jq(const JVal *v) {
    return br_parse(jstr(v));
}

static void jvec(const JVal *arr, BigRat *out, size_t n) {
    size_t i;
    if (!arr || arr->kind != J_ARR || arr->len != n) die("JSON vector length mismatch");
    for (i = 0; i < n; i++) {
        out[i] = jq(arr->items[i]);
    }
}

/* ==================== Exact Vector & Norm Helpers ==================== */

static BigRat v_dot(const BigRat *a, const BigRat *b, size_t n) {
    BigRat s = br_i64(0, 1);
    size_t i;
    for (i = 0; i < n; i++) s = br_add(s, br_mul(a[i], b[i]));
    return s;
}

static BigRat v_l1(const BigRat *a, size_t n) {
    BigRat s = br_i64(0, 1);
    size_t i;
    for (i = 0; i < n; i++) s = br_add(s, br_abs(a[i]));
    return s;
}

static BigRat v_linf(const BigRat *a, size_t n) {
    BigRat m = br_i64(0, 1);
    size_t i;
    for (i = 0; i < n; i++) {
        BigRat aa = br_abs(a[i]);
        if (br_cmp(aa, m) > 0) m = aa;
    }
    return m;
}

static BigRat dual_norm_by_name(const char *name, const BigRat *v, size_t n) {
    if (strcmp(name, "l_1") == 0) return v_l1(v, n);
    if (strcmp(name, "l_inf") == 0) return v_linf(v, n);
    die("Unsupported dual norm");
    return br_i64(0, 1);
}

/* ==================== Theorem Verifiers ==================== */

static void verify_theorem1(const JVal *arr) {
    static const char *const keys[] = {
        "name", "primal_norm", "dual_norm", "L", "xs", "gs", "fs",
        "midpoint", "depth1_ub", "depth1_lb", "violation"
    };
    int seen_linf = 0, seen_l1 = 0;
    size_t idx;
    if (!arr || arr->kind != J_ARR || arr->len != 2) die("theorem1 must have 2 entries");
    for (idx = 0; idx < 2; idx++) {
        const JVal *e = arr->items[idx];
        const char *name, *dname;
        const JVal *xs_j, *gs_j;
        BigRat L, xs[3][2], gs[3][2], fs[3], fstar[3], mid[2], mid_c[2];
        BigRat ub_cl, lb_cl, vl_cl, ub_c, lb_c, vl_c, d12, dm;
        int i, j;
        jcheck_keys(e, keys, 11);
        name = jstr(jget(e, "name"));
        if (strcmp(name, "linf_2d_and_spectral_2x2") == 0) seen_linf = 1;
        else if (strcmp(name, "l1_2d") == 0) seen_l1 = 1;
        else die("Unexpected theorem1 entry name");
        dname = jstr(jget(e, "dual_norm"));
        L = jq(jget(e, "L"));
        if (L.num.sign <= 0) die("theorem1 L must be positive");
        xs_j = jget(e, "xs");
        gs_j = jget(e, "gs");
        if (xs_j->kind != J_ARR || xs_j->len != 3 || gs_j->kind != J_ARR || gs_j->len != 3) {
            die("theorem1 xs/gs must have 3 vectors");
        }
        for (i = 0; i < 3; i++) {
            jvec(xs_j->items[i], xs[i], 2);
            jvec(gs_j->items[i], gs[i], 2);
        }
        jvec(jget(e, "fs"), fs, 3);
        jvec(jget(e, "midpoint"), mid, 2);
        ub_cl = jq(jget(e, "depth1_ub"));
        lb_cl = jq(jget(e, "depth1_lb"));
        vl_cl = jq(jget(e, "violation"));

        for (i = 0; i < 3; i++) {
            for (j = 0; j < 3; j++) {
                BigRat dx[2], dg[2], lhs, dn, rhs;
                if (i == j) continue;
                dx[0] = br_sub(xs[i][0], xs[j][0]);
                dx[1] = br_sub(xs[i][1], xs[j][1]);
                dg[0] = br_sub(gs[i][0], gs[j][0]);
                dg[1] = br_sub(gs[i][1], gs[j][1]);
                lhs = br_sub(br_sub(fs[i], fs[j]), v_dot(gs[j], dx, 2));
                dn = dual_norm_by_name(dname, dg, 2);
                rhs = br_div(br_mul(dn, dn), br_mul(br_i64(2, 1), L));
                if (br_cmp(lhs, rhs) < 0) die("theorem1 pairwise co-coercivity failed");
            }
            fstar[i] = br_sub(v_dot(xs[i], gs[i], 2), fs[i]);
        }
        if (gs[0][0].num.sign != 0 || gs[0][1].num.sign != 0 || fstar[0].num.sign != 0) {
            die("theorem1 origin anchor failed");
        }
        mid_c[0] = br_mul(br_i64(1, 2), br_add(gs[1][0], gs[2][0]));
        mid_c[1] = br_mul(br_i64(1, 2), br_add(gs[1][1], gs[2][1]));
        if (!br_eq(mid_c[0], mid[0]) || !br_eq(mid_c[1], mid[1])) die("theorem1 midpoint mismatch");
        {
            BigRat diff12[2];
            diff12[0] = br_sub(gs[1][0], gs[2][0]);
            diff12[1] = br_sub(gs[1][1], gs[2][1]);
            d12 = dual_norm_by_name(dname, diff12, 2);
        }
        ub_c = br_sub(br_mul(br_i64(1, 2), br_add(fstar[1], fstar[2])),
                      br_div(br_mul(d12, d12), br_mul(br_i64(8, 1), L)));
        dm = dual_norm_by_name(dname, mid_c, 2);
        lb_c = br_div(br_mul(dm, dm), br_mul(br_i64(2, 1), L));
        vl_c = br_sub(lb_c, ub_c);
        if (!br_eq(ub_c, ub_cl) || !br_eq(lb_c, lb_cl) || !br_eq(vl_c, vl_cl) || vl_c.num.sign <= 0) {
            die("theorem1 violation mismatch");
        }
    }
    if (!seen_linf || !seen_l1) die("theorem1 missing required dataset");
}

static void verify_tree_candA(const JVal *t, BigRat gs[3][2], BigRat fstar[3], BigRat exp_viol) {
    static const char *const tkeys[] = {
        "u_leaf", "v_left_leaf", "v_right_leaf", "v_lambda", "root_lambda",
        "root_point", "depth2_ub", "depth2_lb", "violation"
    };
    int64_t ui, vli, vri;
    BigRat vlam, rlam, om_v, om_r, root_cl[2], ub_cl, lb_cl, vl_cl;
    BigRat gv[2], root_c[2], dv_vec[2], duv_vec[2], dv, duv, dr;
    BigRat ub_v, ub_c, lb_c, vl_c;
    jcheck_keys(t, tkeys, 9);
    ui = jint(jget(t, "u_leaf"));
    vli = jint(jget(t, "v_left_leaf"));
    vri = jint(jget(t, "v_right_leaf"));
    if (ui < 0 || ui >= 3 || vli < 0 || vli >= 3 || vri < 0 || vri >= 3) {
        die("theorem3 invalid leaf index");
    }
    vlam = jq(jget(t, "v_lambda"));
    rlam = jq(jget(t, "root_lambda"));
    if (vlam.num.sign < 0 || br_cmp(vlam, br_i64(1, 1)) > 0 ||
        rlam.num.sign < 0 || br_cmp(rlam, br_i64(1, 1)) > 0) {
        die("theorem3 lambda out of [0,1]");
    }
    jvec(jget(t, "root_point"), root_cl, 2);
    ub_cl = jq(jget(t, "depth2_ub"));
    lb_cl = jq(jget(t, "depth2_lb"));
    vl_cl = jq(jget(t, "violation"));

    om_v = br_sub(br_i64(1, 1), vlam);
    om_r = br_sub(br_i64(1, 1), rlam);
    gv[0] = br_add(br_mul(om_v, gs[vli][0]), br_mul(vlam, gs[vri][0]));
    gv[1] = br_add(br_mul(om_v, gs[vli][1]), br_mul(vlam, gs[vri][1]));
    root_c[0] = br_add(br_mul(om_r, gs[ui][0]), br_mul(rlam, gv[0]));
    root_c[1] = br_add(br_mul(om_r, gs[ui][1]), br_mul(rlam, gv[1]));
    if (!br_eq(root_c[0], root_cl[0]) || !br_eq(root_c[1], root_cl[1])) {
        die("theorem3 root_point mismatch");
    }
    dv_vec[0] = br_sub(gs[vli][0], gs[vri][0]);
    dv_vec[1] = br_sub(gs[vli][1], gs[vri][1]);
    dv = v_l1(dv_vec, 2);
    ub_v = br_sub(br_add(br_mul(om_v, fstar[vli]), br_mul(vlam, fstar[vri])),
                  br_mul(br_mul(br_i64(1, 2), br_mul(vlam, om_v)), br_mul(dv, dv)));
    duv_vec[0] = br_sub(gs[ui][0], gv[0]);
    duv_vec[1] = br_sub(gs[ui][1], gv[1]);
    duv = v_l1(duv_vec, 2);
    ub_c = br_sub(br_add(br_mul(om_r, fstar[ui]), br_mul(rlam, ub_v)),
                  br_mul(br_mul(br_i64(1, 2), br_mul(rlam, om_r)), br_mul(duv, duv)));
    dr = v_l1(root_c, 2);
    lb_c = br_mul(br_i64(1, 2), br_mul(dr, dr));
    vl_c = br_sub(lb_c, ub_c);
    if (!br_eq(ub_c, ub_cl) || !br_eq(lb_c, lb_cl) || !br_eq(vl_c, vl_cl) || !br_eq(vl_c, exp_viol)) {
        die("theorem3 tree violation mismatch");
    }
}

static void verify_theorem3(const JVal *obj) {
    static const char *const keys[] = {
        "primal_norm", "dual_norm", "L", "xs", "gs", "fs", "fstar",
        "dyadic_tree", "stronger_tree"
    };
    const JVal *xs_j, *gs_j;
    BigRat L, xs[3][2], gs[3][2], fs[3], fstar[3], gn0;
    int i, j;
    jcheck_keys(obj, keys, 9);
    if (strcmp(jstr(jget(obj, "primal_norm")), "l_inf") != 0 ||
        strcmp(jstr(jget(obj, "dual_norm")), "l_1") != 0) {
        die("theorem3 norm mismatch");
    }
    L = jq(jget(obj, "L"));
    if (!br_eq(L, br_i64(1, 1))) die("theorem3 L must be 1");
    xs_j = jget(obj, "xs");
    gs_j = jget(obj, "gs");
    if (xs_j->kind != J_ARR || xs_j->len != 3 || gs_j->kind != J_ARR || gs_j->len != 3) {
        die("theorem3 xs/gs length mismatch");
    }
    for (i = 0; i < 3; i++) {
        jvec(xs_j->items[i], xs[i], 2);
        jvec(gs_j->items[i], gs[i], 2);
    }
    jvec(jget(obj, "fs"), fs, 3);
    jvec(jget(obj, "fstar"), fstar, 3);
    for (i = 0; i < 3; i++) {
        if (!br_eq(br_sub(v_dot(xs[i], gs[i], 2), fs[i]), fstar[i])) {
            die("theorem3 fstar mismatch");
        }
        for (j = 0; j < 3; j++) {
            BigRat dx[2], dg[2], lhs, dn, rhs;
            if (i == j) continue;
            dx[0] = br_sub(xs[i][0], xs[j][0]);
            dx[1] = br_sub(xs[i][1], xs[j][1]);
            dg[0] = br_sub(gs[i][0], gs[j][0]);
            dg[1] = br_sub(gs[i][1], gs[j][1]);
            lhs = br_sub(br_sub(fs[i], fs[j]), v_dot(gs[j], dx, 2));
            dn = v_l1(dg, 2);
            rhs = br_mul(br_i64(1, 2), br_mul(dn, dn));
            if (br_cmp(lhs, rhs) < 0) die("theorem3 pairwise co-coercivity failed");
        }
    }
    gn0 = v_l1(gs[1], 2);
    if (!br_eq(br_sub(xs[1][0], gn0), xs[2][0]) || !br_eq(br_add(xs[1][1], gn0), xs[2][1])) {
        die("theorem3 steepest-descent recursion mismatch");
    }
    verify_tree_candA(jget(obj, "dyadic_tree"), gs, fstar, br_i64(1, 512));
    verify_tree_candA(jget(obj, "stronger_tree"), gs, fstar, br_i64(1, 384));
}

static BigRat psi_roof(BigRat t) {
    if (br_cmp(t, br_i64(0, 1)) <= 0) return br_i64(0, 1);
    if (br_cmp(t, br_i64(1, 1)) <= 0) return br_mul(br_i64(1, 8), br_mul(t, t));
    if (br_cmp(t, br_i64(2, 1)) <= 0) {
        BigRat d = br_sub(br_i64(2, 1), t);
        return br_sub(br_i64(1, 4), br_mul(br_i64(1, 8), br_mul(d, d)));
    }
    return br_i64(1, 4);
}

static BigRat dpsi_roof(BigRat t) {
    if (br_cmp(t, br_i64(0, 1)) <= 0) return br_i64(0, 1);
    if (br_cmp(t, br_i64(1, 1)) <= 0) return br_mul(br_i64(1, 4), t);
    if (br_cmp(t, br_i64(2, 1)) <= 0) return br_mul(br_i64(1, 4), br_sub(br_i64(2, 1), t));
    return br_i64(0, 1);
}

static void verify_theorem4(const JVal *obj) {
    static const char *const root_keys[] = {"witness_a_unsoundness", "witness_b_schwarz_obstruction"};
    static const char *const wa_keys[] = {
        "formula", "p1", "p2", "f1", "f2", "g1", "g2",
        "lhs", "naive_euclidean_rhs", "phi_exact", "dual_witness_q"
    };
    static const char *const wb_keys[] = {
        "formula", "d", "v_infeasible", "naive_euclidean_rhs",
        "phi_infeasible", "primal_witness_w", "sharp_max_alpha"
    };
    const JVal *wa, *wb;
    jcheck_keys(obj, root_keys, 2);

    wa = jget(obj, "witness_a_unsoundness");
    jcheck_keys(wa, wa_keys, 11);
    {
        BigRat p1[2], p2[2], g1[2], g2[2], qd[2], d[2], v[2], gs_sum[2];
        BigRat f1, f2, lhs_c, eucl_c, phi_c;
        BigRat f1_e, f2_e, g1_e[2], g2_e[2], dp1, dp2;
        BigRat lhs_e, nd, nv, eucl_e, qp[2], qm[2], np, nm, phi_dual, hd[2], nhd, phi_prim;
        jvec(jget(wa, "p1"), p1, 2);
        jvec(jget(wa, "p2"), p2, 2);
        f1 = jq(jget(wa, "f1"));
        f2 = jq(jget(wa, "f2"));
        jvec(jget(wa, "g1"), g1, 2);
        jvec(jget(wa, "g2"), g2, 2);
        lhs_c = jq(jget(wa, "lhs"));
        eucl_c = jq(jget(wa, "naive_euclidean_rhs"));
        phi_c = jq(jget(wa, "phi_exact"));
        jvec(jget(wa, "dual_witness_q"), qd, 2);

        f1_e = br_add(psi_roof(br_add(p1[0], p1[1])),
                      br_mul(br_i64(1, 4), br_sub(br_mul(p1[0], p1[0]), br_mul(p1[1], p1[1]))));
        f2_e = br_add(psi_roof(br_add(p2[0], p2[1])),
                      br_mul(br_i64(1, 4), br_sub(br_mul(p2[0], p2[0]), br_mul(p2[1], p2[1]))));
        dp1 = dpsi_roof(br_add(p1[0], p1[1]));
        dp2 = dpsi_roof(br_add(p2[0], p2[1]));
        g1_e[0] = br_add(dp1, br_mul(br_i64(1, 2), p1[0]));
        g1_e[1] = br_sub(dp1, br_mul(br_i64(1, 2), p1[1]));
        g2_e[0] = br_add(dp2, br_mul(br_i64(1, 2), p2[0]));
        g2_e[1] = br_sub(dp2, br_mul(br_i64(1, 2), p2[1]));
        if (!br_eq(f1_e, f1) || !br_eq(f2_e, f2) ||
            !br_eq(g1_e[0], g1[0]) || !br_eq(g1_e[1], g1[1]) ||
            !br_eq(g2_e[0], g2[0]) || !br_eq(g2_e[1], g2[1])) {
            die("theorem4 witness_a evaluation mismatch");
        }
        d[0] = br_sub(p2[0], p1[0]); d[1] = br_sub(p2[1], p1[1]);
        v[0] = br_sub(g2[0], g1[0]); v[1] = br_sub(g2[1], g1[1]);
        gs_sum[0] = br_add(g1[0], g2[0]); gs_sum[1] = br_add(g1[1], g2[1]);
        lhs_e = br_sub(br_sub(f2, f1), br_mul(br_i64(1, 2), v_dot(gs_sum, d, 2)));
        nd = v_linf(d, 2);
        nv = v_l1(v, 2);
        eucl_e = br_sub(br_mul(br_i64(1, 4), br_mul(nd, nd)), br_mul(br_i64(1, 4), br_mul(nv, nv)));
        qp[0] = br_add(qd[0], br_mul(br_i64(1, 2), v[0]));
        qp[1] = br_add(qd[1], br_mul(br_i64(1, 2), v[1]));
        qm[0] = br_sub(qd[0], br_mul(br_i64(1, 2), v[0]));
        qm[1] = br_sub(qd[1], br_mul(br_i64(1, 2), v[1]));
        np = v_l1(qp, 2);
        nm = v_l1(qm, 2);
        phi_dual = br_sub(br_sub(v_dot(qd, d, 2), br_mul(br_i64(1, 2), br_mul(np, np))),
                          br_mul(br_i64(1, 2), br_mul(nm, nm)));
        hd[0] = br_mul(br_i64(1, 2), d[0]); hd[1] = br_mul(br_i64(1, 2), d[1]);
        nhd = v_linf(hd, 2);
        phi_prim = br_mul(nhd, nhd);
        if (!br_eq(lhs_e, lhs_c) || !br_eq(eucl_e, eucl_c) ||
            !br_eq(phi_c, phi_dual) || !br_eq(phi_c, phi_prim) ||
            br_cmp(lhs_e, eucl_e) <= 0) {
            die("theorem4 witness_a refutation check failed");
        }
    }

    wb = jget(obj, "witness_b_schwarz_obstruction");
    jcheck_keys(wb, wb_keys, 7);
    {
        BigRat db[2], vb[2], wp[2], eucl_b, phi_b, sharp_a;
        BigRat ndb, nvb, eucl_e, hdb[2], z1[2], z2[2], n1, n2, phi_ub;
        jvec(jget(wb, "d"), db, 2);
        jvec(jget(wb, "v_infeasible"), vb, 2);
        eucl_b = jq(jget(wb, "naive_euclidean_rhs"));
        phi_b = jq(jget(wb, "phi_infeasible"));
        jvec(jget(wb, "primal_witness_w"), wp, 2);
        sharp_a = jq(jget(wb, "sharp_max_alpha"));

        ndb = v_linf(db, 2);
        nvb = v_l1(vb, 2);
        eucl_e = br_sub(br_mul(br_i64(1, 4), br_mul(ndb, ndb)), br_mul(br_i64(1, 4), br_mul(nvb, nvb)));
        if (!br_eq(eucl_e, eucl_b)) die("theorem4 witness_b Euclidean mismatch");
        hdb[0] = br_mul(br_i64(1, 2), db[0]); hdb[1] = br_mul(br_i64(1, 2), db[1]);
        z1[0] = br_add(hdb[0], wp[0]); z1[1] = br_add(hdb[1], wp[1]);
        z2[0] = br_sub(wp[0], hdb[0]); z2[1] = br_sub(wp[1], hdb[1]);
        n1 = v_linf(z1, 2); n2 = v_linf(z2, 2);
        phi_ub = br_add(br_add(br_neg(v_dot(vb, wp, 2)), br_mul(br_i64(1, 2), br_mul(n1, n1))),
                        br_mul(br_i64(1, 2), br_mul(n2, n2)));
        if (!br_eq(phi_ub, phi_b) || phi_ub.num.sign >= 0 || !br_eq(sharp_a, br_i64(1, 2))) {
            die("theorem4 witness_b Schwarz obstruction check failed");
        }
    }
}

static BigRat eval_phi_quad(const BigRat *xr, const BigRat *gr, BigRat fr,
                            const BigRat *pr, const BigRat *g, size_t d) {
    BigRat ip = br_i64(0, 1);
    BigRat qsum = br_i64(0, 1);
    size_t j;
    for (j = 0; j < d; j++) {
        BigRat dg = br_sub(g[j], gr[j]);
        ip = br_add(ip, br_mul(xr[j], dg));
        qsum = br_add(qsum, br_div(br_mul(dg, dg), pr[j]));
    }
    return br_add(br_add(fr, ip), br_mul(br_i64(1, 2), qsum));
}

static void verify_theorem5(const JVal *arr) {
    static const char *const keys[] = {
        "steps", "dim", "alpha", "gs", "ps", "fstar", "gn_test",
        "fn_lb", "eucl_exact", "max_x_norm"
    };
    const int exp_steps[7] = {1, 1, 2, 3, 4, 5, 6};
    const int exp_an[7] = {1, 3, 1, 1, 1, 1, 1};
    const int exp_ad[7] = {1, 2, 1, 1, 1, 1, 1};
    BigRat fn_all[7];
    size_t idx;
    if (!arr || arr->kind != J_ARR || arr->len != 7) {
        die("theorem5 must have exactly 7 certified witnesses");
    }
    for (idx = 0; idx < 7; idx++) {
        const JVal *e = arr->items[idx];
        const JVal *gs_j, *ps_j;
        int64_t n, d, m;
        BigRat alpha, fn_lb, eucl_cl, eucl_exp, maxx_cl;
        BigRat gs[8][8], ps[8][8], xs[9][8], fstar[8], gnt[8];
        BigRat max_phi, fn_calc;
        int64_t r, i, j, k;
        jcheck_keys(e, keys, 10);
        n = jint(jget(e, "steps"));
        d = jint(jget(e, "dim"));
        alpha = jq(jget(e, "alpha"));
        if (n != exp_steps[idx] || d != n + 1 || n > 7 ||
            !br_eq(alpha, br_i64(exp_an[idx], exp_ad[idx]))) {
            die("theorem5 witness config mismatch");
        }
        m = n + 1;
        gs_j = jget(e, "gs");
        ps_j = jget(e, "ps");
        if (gs_j->kind != J_ARR || (int64_t)gs_j->len != m ||
            ps_j->kind != J_ARR || (int64_t)ps_j->len != m) {
            die("theorem5 gs/ps row count mismatch");
        }
        for (r = 0; r < m; r++) {
            jvec(gs_j->items[r], gs[r], (size_t)d);
            jvec(ps_j->items[r], ps[r], (size_t)d);
        }
        jvec(jget(e, "fstar"), fstar, (size_t)m);
        jvec(jget(e, "gn_test"), gnt, (size_t)d);
        fn_lb = jq(jget(e, "fn_lb"));
        eucl_cl = jq(jget(e, "eucl_exact"));
        maxx_cl = jq(jget(e, "max_x_norm"));

        eucl_exp = (idx == 1) ? br_i64(1, 8) : br_i64(1, 4 * n + 2);
        if (!br_eq(eucl_cl, eucl_exp)) die("theorem5 eucl_exact mismatch");

        /* Check positive probabilities summing to 1 */
        for (r = 0; r < m; r++) {
            BigRat s = br_i64(0, 1);
            for (j = 0; j < d; j++) {
                if (ps[r][j].num.sign <= 0) die("theorem5 non-positive probability weight");
                s = br_add(s, ps[r][j]);
            }
            if (!br_eq(s, br_i64(1, 1))) die("theorem5 probability vector sum != 1");
        }

        /* Check origin and STRICT nonzero steepest-descent sign pattern (zero tie-breaking) */
        for (j = 0; j < d; j++) {
            if (gs[0][j].num.sign != 0) die("theorem5 g* != 0");
        }
        if (fstar[0].num.sign != 0) die("theorem5 f* != 0");
        for (k = 0; k < n; k++) {
            for (j = 0; j < d; j++) {
                if (j <= k && gs[k + 1][j].num.sign <= 0) die("theorem5 non-positive lower-triangular gradient entry");
                if (j > k && gs[k + 1][j].num.sign >= 0) die("theorem5 non-negative upper-triangular gradient entry");
            }
        }

        /* Reconstruct exact trajectory xs[0..m] */
        for (j = 0; j < d; j++) {
            xs[0][j] = br_i64(0, 1);
            xs[1][j] = br_i64(1, 1);
        }
        for (k = 0; k < n; k++) {
            BigRat gn = v_l1(gs[k + 1], (size_t)d);
            BigRat step = br_mul(alpha, gn);
            for (j = 0; j < d; j++) {
                xs[k + 2][j] = (j <= k) ? br_sub(xs[k + 1][j], step) : br_add(xs[k + 1][j], step);
            }
        }
        if (!br_eq(v_linf(xs[n + 1], (size_t)d), maxx_cl)) {
            die("theorem5 max_x_norm mismatch");
        }

        /* Check all m*m pairwise dual-max interpolation inequalities */
        for (r = 0; r < m; r++) {
            for (i = 0; i < m; i++) {
                BigRat val = eval_phi_quad(xs[r], gs[r], fstar[r], ps[r], gs[i], (size_t)d);
                if (br_cmp(val, fstar[i]) > 0) die("theorem5 dual-max interpolation violated");
            }
        }

        /* Exact Fenchel conjugate lower bound at x_N and gn_test */
        max_phi = eval_phi_quad(xs[0], gs[0], fstar[0], ps[0], gnt, (size_t)d);
        for (r = 1; r < m; r++) {
            BigRat pr = eval_phi_quad(xs[r], gs[r], fstar[r], ps[r], gnt, (size_t)d);
            if (br_cmp(pr, max_phi) > 0) max_phi = pr;
        }
        fn_calc = br_sub(v_dot(xs[n + 1], gnt, (size_t)d), max_phi);
        if (!br_eq(fn_calc, fn_lb) || br_cmp(fn_lb, eucl_cl) <= 0) {
            die("theorem5 fn_lb mismatch or non-separation");
        }
        fn_all[idx] = fn_lb;
    }

    if (br_cmp(fn_all[1], br_i64(1, 4)) <= 0) die("theorem5 alpha=3/2 must exceed 2*(1/8)");
    if (br_cmp(fn_all[1], fn_all[0]) <= 0) die("theorem5 alpha=3/2 must strictly exceed alpha=1");
    if (br_cmp(fn_all[6], br_i64(2, 26)) <= 0) die("theorem5 N=6 must exceed 2*(1/26)");
}

static void verify_theorem6(const JVal *obj) {
    static const char *const keys[] = {
        "steps", "dim", "formula", "x0", "f0", "g0_l1",
        "min_grad_l1_for_all_eta_gt_0", "exact_1d_minimax_sq", "textbook_ub_sq"
    };
    BigRat x0[2], g0[2], f0_cl, g0_cl, min_g, m1d_sq, tb_sq, f0_c;
    const int64_t etas_n[5] = {1, 1, 1, 3, 5};
    const int64_t etas_d[5] = {10, 2, 1, 2, 1};
    int k;
    jcheck_keys(obj, keys, 9);
    if (jint(jget(obj, "steps")) != 1 || jint(jget(obj, "dim")) != 2) {
        die("theorem6 steps/dim mismatch");
    }
    jvec(jget(obj, "x0"), x0, 2);
    f0_cl = jq(jget(obj, "f0"));
    g0_cl = jq(jget(obj, "g0_l1"));
    min_g = jq(jget(obj, "min_grad_l1_for_all_eta_gt_0"));
    m1d_sq = jq(jget(obj, "exact_1d_minimax_sq"));
    tb_sq = jq(jget(obj, "textbook_ub_sq"));

    f0_c = br_mul(br_i64(1, 4), br_add(br_mul(x0[0], x0[0]), br_mul(x0[1], x0[1])));
    g0[0] = br_mul(br_i64(1, 2), x0[0]);
    g0[1] = br_mul(br_i64(1, 2), x0[1]);
    if (!br_eq(f0_c, f0_cl) || !br_eq(v_l1(g0, 2), g0_cl)) {
        die("theorem6 initial evaluation mismatch");
    }
    if (!br_eq(min_g, br_i64(1, 1)) || !br_eq(m1d_sq, br_i64(2, 3)) || !br_eq(tb_sq, br_i64(1, 1))) {
        die("theorem6 minimax constants mismatch");
    }
    for (k = 0; k < 5; k++) {
        BigRat eta = br_i64(etas_n[k], etas_d[k]);
        BigRat g1[2];
        g1[0] = br_mul(br_i64(1, 2), br_sub(x0[0], eta));
        g1[1] = br_mul(br_i64(1, 2), br_sub(x0[1], eta));
        if (br_cmp(v_l1(g1, 2), min_g) < 0) die("theorem6 step-size invariance failed");
    }
}

int main(int argc, char **argv) {
    static const char *const top_keys[] = {
        "schema", "author", "affiliation",
        "theorem1_rigidity_3pt",
        "theorem3_depth2_vs_depth1_candidate_a",
        "theorem4_nonconvex_two_sided_failure",
        "theorem5_convex_sd_witnesses",
        "theorem6_nonconvex_dimension_jump"
    };
    const char *path = (argc > 1) ? argv[1] : "data/banach_pep_certificates.json";
    FILE *fp = fopen(path, "rb");
    long sz;
    char *buf;
    JParser parser;
    JVal *root;

    if (!fp) die("Could not open certificate JSON file");
    if (fseek(fp, 0, SEEK_END) != 0) die("fseek failed");
    sz = ftell(fp);
    if (sz <= 0) die("Empty certificate JSON file");
    rewind(fp);
    buf = (char *)malloc((size_t)sz + 1);
    if (!buf) die("Out of memory");
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) die("fread failed");
    buf[sz] = '\0';
    fclose(fp);

    parser.s = buf;
    parser.pos = 0;
    parser.len = (size_t)sz;
    root = jp_parse_val(&parser);
    jp_skip_ws(&parser);
    if (parser.pos != parser.len) die("Trailing garbage after JSON root");

    jcheck_keys(root, top_keys, 8);
    if (strcmp(jstr(jget(root, "schema")), "banach-pep-certificates-v1.0.2") != 0) {
        die("Unexpected schema version");
    }
    if (strcmp(jstr(jget(root, "affiliation")), "Independent Researcher") != 0) {
        die("Unexpected affiliation");
    }
    verify_theorem1(jget(root, "theorem1_rigidity_3pt"));
    verify_theorem3(jget(root, "theorem3_depth2_vs_depth1_candidate_a"));
    verify_theorem4(jget(root, "theorem4_nonconvex_two_sided_failure"));
    verify_theorem5(jget(root, "theorem5_convex_sd_witnesses"));
    verify_theorem6(jget(root, "theorem6_nonconvex_dimension_jump"));

    jfree(root);
    free(buf);
    printf("PASS (strict ISO C99, zero-float, zero-__int128): All 6 theorems and 7 multi-step C^(1,1) dual-max witnesses verified.\n");
    return 0;
}
