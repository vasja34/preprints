//! Minimal, zero-dependency exact arbitrary-precision integers and rationals
//! used to verify Montgomery differential-addition content across all 24 curves
//! and 2,880 point pairs without overflow.

use std::cmp::Ordering;
use std::ops::{Add, Mul, Neg, Sub};

/// Arbitrary-precision signed integer stored in sign-magnitude base `2^32`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigInt {
    neg: bool,
    limbs: Vec<u32>,
}

impl BigInt {
    /// Zero constant.
    #[must_use]
    pub fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    /// One constant.
    #[must_use]
    pub fn one() -> Self {
        Self::from_u64(1)
    }

    /// Construct from an unsigned 64-bit integer.
    #[must_use]
    pub fn from_u64(v: u64) -> Self {
        let mut limbs = Vec::new();
        let lo = (v & 0xffff_ffff) as u32;
        let hi = (v >> 32) as u32;
        if hi != 0 {
            limbs.push(lo);
            limbs.push(hi);
        } else if lo != 0 {
            limbs.push(lo);
        }
        Self { neg: false, limbs }
    }

    /// Construct from a signed 64-bit integer.
    #[must_use]
    pub fn from_i64(v: i64) -> Self {
        let neg = v < 0;
        let mag = v.unsigned_abs();
        let mut out = Self::from_u64(mag);
        if !out.is_zero() {
            out.neg = neg;
        }
        out
    }

    /// Construct from a signed 128-bit integer.
    #[must_use]
    pub fn from_i128(v: i128) -> Self {
        let neg = v < 0;
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag & 0xffff_ffff) as u32);
            mag >>= 32;
        }
        Self {
            neg: neg && !limbs.is_empty(),
            limbs,
        }
    }

    /// True iff the value is zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    /// True iff the value is strictly negative.
    #[must_use]
    pub fn is_negative(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    /// Absolute value.
    #[must_use]
    pub fn abs(&self) -> Self {
        Self {
            neg: false,
            limbs: self.limbs.clone(),
        }
    }

    /// Bit length of the magnitude (`0` for zero).
    #[must_use]
    pub fn bit_len(&self) -> usize {
        match self.limbs.last() {
            None => 0,
            Some(&top) => (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
        }
    }

    /// Convert to `u128` when non-negative and within 128 bits.
    #[must_use]
    pub fn to_u128(&self) -> Option<u128> {
        if self.neg || self.limbs.len() > 4 {
            return None;
        }
        let mut acc = 0u128;
        for &limb in self.limbs.iter().rev() {
            acc = (acc << 32) | u128::from(limb);
        }
        Some(acc)
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        match a.len().cmp(&b.len()) {
            Ordering::Equal => {
                for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
                    match x.cmp(&y) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let x = u64::from(*a.get(i).unwrap_or(&0));
            let y = u64::from(*b.get(i).unwrap_or(&0));
            let s = x + y + carry;
            out.push((s & 0xffff_ffff) as u32);
            carry = s >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Assumes `|a| >= |b|`.
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for (i, &xv) in a.iter().enumerate() {
            let x = i64::from(xv);
            let y = i64::from(*b.get(i).unwrap_or(&0));
            let mut d = x - y - borrow;
            if d < 0 {
                d += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u32; a.len() + b.len()];
        for (i, &x) in a.iter().enumerate() {
            let mut carry = 0u64;
            let xv = u64::from(x);
            for (j, &y) in b.iter().enumerate() {
                let acc = u64::from(out[i + j]) + xv * u64::from(y) + carry;
                out[i + j] = (acc & 0xffff_ffff) as u32;
                carry = acc >> 32;
            }
            out[i + b.len()] = carry as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    /// Remainder of magnitude modulo a small positive `u32`.
    #[must_use]
    pub fn rem_u32(&self, d: u32) -> u32 {
        assert!(d != 0, "division by zero");
        let dv = u64::from(d);
        let mut r = 0u64;
        for &limb in self.limbs.iter().rev() {
            r = ((r << 32) | u64::from(limb)) % dv;
        }
        r as u32
    }

    /// Exact quotient and remainder of magnitude by a small positive `u32`.
    #[must_use]
    pub fn div_rem_u32(&self, d: u32) -> (Self, u32) {
        assert!(d != 0, "division by zero");
        let dv = u64::from(d);
        let mut q = vec![0u32; self.limbs.len()];
        let mut r = 0u64;
        for i in (0..self.limbs.len()).rev() {
            let cur = (r << 32) | u64::from(self.limbs[i]);
            q[i] = (cur / dv) as u32;
            r = cur % dv;
        }
        let mut out = Self {
            neg: self.neg,
            limbs: q,
        };
        out.trim();
        (out, r as u32)
    }

    fn shl_one_mut(&mut self) {
        let mut carry = 0u32;
        for limb in &mut self.limbs {
            let next = *limb >> 31;
            *limb = (*limb << 1) | carry;
            carry = next;
        }
        if carry != 0 {
            self.limbs.push(carry);
        }
    }

    fn set_bit_mut(&mut self, bit: usize) {
        let idx = bit / 32;
        let off = bit % 32;
        if self.limbs.len() <= idx {
            self.limbs.resize(idx + 1, 0);
        }
        self.limbs[idx] |= 1u32 << off;
    }

    fn get_bit(&self, bit: usize) -> bool {
        let idx = bit / 32;
        let off = bit % 32;
        self.limbs
            .get(idx)
            .is_some_and(|&limb| ((limb >> off) & 1) != 0)
    }

    /// Non-negative magnitude division `(q, r)` with `|self| = q * |rhs| + r` and `0 <= r < |rhs|`.
    #[must_use]
    pub fn div_rem_mag(&self, rhs: &Self) -> (Self, Self) {
        assert!(!rhs.is_zero(), "division by zero");
        match Self::cmp_mag(&self.limbs, &rhs.limbs) {
            Ordering::Less => (Self::zero(), self.abs()),
            Ordering::Equal => (Self::one(), Self::zero()),
            Ordering::Greater => {
                if rhs.limbs.len() == 1 {
                    let (q, r) = self.abs().div_rem_u32(rhs.limbs[0]);
                    return (q, Self::from_u64(u64::from(r)));
                }
                let nbits = self.bit_len();
                let mut q = Self::zero();
                let mut r = Self::zero();
                for bit in (0..nbits).rev() {
                    r.shl_one_mut();
                    if self.get_bit(bit) {
                        if r.limbs.is_empty() {
                            r.limbs.push(1);
                        } else {
                            r.limbs[0] |= 1;
                        }
                    }
                    if Self::cmp_mag(&r.limbs, &rhs.limbs) != Ordering::Less {
                        r.limbs = Self::sub_mag(&r.limbs, &rhs.limbs);
                        r.trim();
                        q.set_bit_mut(bit);
                    }
                }
                q.trim();
                r.trim();
                (q, r)
            }
        }
    }

    /// Exact division assuming `rhs ∣ self`.
    #[must_use]
    pub fn div_exact(&self, rhs: &Self) -> Self {
        let (mut q, r) = self.div_rem_mag(rhs);
        debug_assert!(r.is_zero(), "non-exact division");
        if !q.is_zero() {
            q.neg = self.neg ^ rhs.neg;
        }
        q
    }

    fn trailing_zeros_mag(limbs: &[u32]) -> usize {
        let mut tz = 0usize;
        for &limb in limbs {
            if limb == 0 {
                tz += 32;
            } else {
                tz += limb.trailing_zeros() as usize;
                break;
            }
        }
        tz
    }

    fn shr_mag(limbs: &[u32], bits: usize) -> Vec<u32> {
        if bits == 0 || limbs.is_empty() {
            return limbs.to_vec();
        }
        let word_shift = bits / 32;
        if word_shift >= limbs.len() {
            return Vec::new();
        }
        let bit_shift = bits % 32;
        let mut out = Vec::with_capacity(limbs.len() - word_shift);
        if bit_shift == 0 {
            out.extend_from_slice(&limbs[word_shift..]);
        } else {
            let rem = 32 - bit_shift;
            for i in word_shift..limbs.len() {
                let lo = limbs[i] >> bit_shift;
                let hi = if i + 1 < limbs.len() {
                    limbs[i + 1] << rem
                } else {
                    0
                };
                out.push(lo | hi);
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn shl_mag(limbs: &[u32], bits: usize) -> Vec<u32> {
        if bits == 0 || limbs.is_empty() {
            return limbs.to_vec();
        }
        let word_shift = bits / 32;
        let bit_shift = bits % 32;
        let mut out = vec![0u32; word_shift];
        if bit_shift == 0 {
            out.extend_from_slice(limbs);
        } else {
            let rem = 32 - bit_shift;
            let mut carry = 0u32;
            for &limb in limbs {
                out.push((limb << bit_shift) | carry);
                carry = limb >> rem;
            }
            if carry != 0 {
                out.push(carry);
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    /// Non-negative greatest common divisor using binary Stein's algorithm.
    #[must_use]
    pub fn gcd(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.abs();
        }
        if other.is_zero() {
            return self.abs();
        }
        let mut u = self.limbs.clone();
        let mut v = other.limbs.clone();
        let shift_u = Self::trailing_zeros_mag(&u);
        let shift_v = Self::trailing_zeros_mag(&v);
        let common = shift_u.min(shift_v);
        u = Self::shr_mag(&u, shift_u);
        v = Self::shr_mag(&v, shift_v);
        loop {
            match Self::cmp_mag(&u, &v) {
                Ordering::Equal => break,
                Ordering::Greater => {
                    u = Self::sub_mag(&u, &v);
                    let tz = Self::trailing_zeros_mag(&u);
                    u = Self::shr_mag(&u, tz);
                }
                Ordering::Less => {
                    v = Self::sub_mag(&v, &u);
                    let tz = Self::trailing_zeros_mag(&v);
                    v = Self::shr_mag(&v, tz);
                }
            }
        }
        let mut out = Self {
            neg: false,
            limbs: Self::shl_mag(&u, common),
        };
        out.trim();
        out
    }

    /// Prime-adic valuation `v_p(|self|)` for a prime `p`.
    #[must_use]
    pub fn valuation_u32(&self, p: u32) -> u32 {
        assert!(!self.is_zero() && p >= 2);
        let mut cur = self.abs();
        let mut v = 0u32;
        loop {
            let (q, r) = cur.div_rem_u32(p);
            if r != 0 {
                break;
            }
            cur = q;
            v += 1;
        }
        v
    }

    /// Strip all prime factors dividing `bad` from `|self|`.
    #[must_use]
    pub fn strip_bad(&self, bad: &Self) -> Self {
        let mut cur = self.abs();
        let b = bad.abs();
        loop {
            let g = cur.gcd(&b);
            if g.limbs.len() == 1 && g.limbs[0] == 1 {
                break;
            }
            cur = cur.div_exact(&g);
        }
        cur
    }
}

impl Neg for &BigInt {
    type Output = BigInt;
    fn neg(self) -> BigInt {
        if self.is_zero() {
            BigInt::zero()
        } else {
            BigInt {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }
}

impl Neg for BigInt {
    type Output = BigInt;
    fn neg(mut self) -> BigInt {
        if !self.is_zero() {
            self.neg = !self.neg;
        }
        self
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, rhs: &BigInt) -> BigInt {
        if self.neg == rhs.neg {
            let mut out = BigInt {
                neg: self.neg,
                limbs: BigInt::add_mag(&self.limbs, &rhs.limbs),
            };
            out.trim();
            out
        } else {
            match BigInt::cmp_mag(&self.limbs, &rhs.limbs) {
                Ordering::Equal => BigInt::zero(),
                Ordering::Greater => {
                    let mut out = BigInt {
                        neg: self.neg,
                        limbs: BigInt::sub_mag(&self.limbs, &rhs.limbs),
                    };
                    out.trim();
                    out
                }
                Ordering::Less => {
                    let mut out = BigInt {
                        neg: rhs.neg,
                        limbs: BigInt::sub_mag(&rhs.limbs, &self.limbs),
                    };
                    out.trim();
                    out
                }
            }
        }
    }
}

impl Sub for &BigInt {
    type Output = BigInt;
    fn sub(self, rhs: &BigInt) -> BigInt {
        let neg_rhs = -rhs;
        self + &neg_rhs
    }
}

impl Mul for &BigInt {
    type Output = BigInt;
    fn mul(self, rhs: &BigInt) -> BigInt {
        let mut out = BigInt {
            neg: self.neg != rhs.neg,
            limbs: BigInt::mul_mag(&self.limbs, &rhs.limbs),
        };
        out.trim();
        out
    }
}

/// Reduced exact rational `num / den` with `den > 0` and `gcd(|num|, den) = 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigInt,
}

impl BigRat {
    /// Construct and reduce `num / den`.
    #[must_use]
    pub fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "zero denominator");
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        if num.is_zero() {
            return Self {
                num: BigInt::zero(),
                den: BigInt::one(),
            };
        }
        let g = num.gcd(&den);
        if !(g.limbs.len() == 1 && g.limbs[0] == 1) {
            num = num.div_exact(&g);
            den = den.div_exact(&g);
        }
        Self { num, den }
    }

    /// Construct from an integer.
    #[must_use]
    pub fn from_i64(v: i64) -> Self {
        Self {
            num: BigInt::from_i64(v),
            den: BigInt::one(),
        }
    }

    /// Exact addition.
    #[must_use]
    pub fn add_ref(&self, rhs: &Self) -> Self {
        let n = &(&self.num * &rhs.den) + &(&rhs.num * &self.den);
        let d = &self.den * &rhs.den;
        Self::new(n, d)
    }

    /// Exact subtraction.
    #[must_use]
    pub fn sub_ref(&self, rhs: &Self) -> Self {
        let n = &(&self.num * &rhs.den) - &(&rhs.num * &self.den);
        let d = &self.den * &rhs.den;
        Self::new(n, d)
    }

    /// Exact multiplication.
    #[must_use]
    pub fn mul_ref(&self, rhs: &Self) -> Self {
        let n = &self.num * &rhs.num;
        let d = &self.den * &rhs.den;
        Self::new(n, d)
    }

    /// Exact division.
    #[must_use]
    pub fn div_ref(&self, rhs: &Self) -> Self {
        let n = &self.num * &rhs.den;
        let d = &self.den * &rhs.num;
        Self::new(n, d)
    }
}
