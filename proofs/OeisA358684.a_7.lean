import FormalConjectures.OEIS.«358684»
import Mathlib.Tactic.ReduceModChar

/-! Single-factor Pocklington certificates (via q-th roots of unity d + 1 mod p) for F_7.
Each prime in the chain has a single prime factor q ∣ p - 1 with q^2 > p.
Original proof credited to @RhizomeSlopGenerator; modular powers by `reduce_mod_char`
as in PR 111915 by @iansltx and PR 157143. The order bound uses the whole residue ring. -/

namespace OMA

theorem pock (p q d : ℕ) (hq : q.Prime)
    (h : 1 < p ∧ p < q * q ∧ Nat.gcd d p = 1 := by decide +kernel)
    (hpow : ((d : ZMod p) + 1) ^ q = 1 := by reduce_mod_char) :
    p.Prime := by
  obtain ⟨hp, hqq, hg⟩ := h
  by_contra hnp
  set r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have : Fact r.Prime := ⟨hr⟩
  have : Fact q.Prime := ⟨hq⟩
  have hm : ((d : ZMod r) + 1) ^ q = 1 := by
    simpa only [map_pow, map_add, map_natCast, map_one] using
      congrArg (ZMod.castHom hrp (ZMod r)) hpow
  have hne : (d : ZMod r) + 1 ≠ 1 := fun hb =>
    hr.not_dvd_one (hg ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff d r).mp (by simpa using hb)) hrp)
  -- The order already fits in the whole residue ring, which has r elements.
  have hqr : q ≤ r := by
    rw [← ZMod.card r, ← orderOf_eq_prime hm hne]
    exact orderOf_le_card_univ
  exact (not_lt_of_ge ((Nat.mul_le_mul hqr hqr).trans (by
    simpa [sq, r] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp))) hqq

/-- The least prime factor of a product of two ordered primes is the first prime. -/
private theorem minFac_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≤ q) :
    (p * q).minFac = p := by
  have lo := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hr := Nat.minFac_prime (n := p * q) (by nlinarith [hp.two_le, hq.two_le])
  have hd := hr.dvd_mul.mp (Nat.minFac_dvd (p * q))
  rw [Nat.prime_dvd_prime_iff_eq hr hp, Nat.prime_dvd_prime_iff_eq hr hq] at hd
  omega

end OMA

open OMA in
theorem OMA.solution : type_of% @OeisA358684.a_7 := by
  let p := 59649589127497217
  let q := 5704689200685129054721
  have hp : p.Prime :=
    pock _ 116503103764643 55 (pock _ 18533742247 2235 (pock _ 1896229 478 (by norm_num)))
  have hq : q.Prime :=
    pock _ 733803839347 2500924644267550558591 (pock _ 55515497 1146 (by norm_num))
  rw [OeisA358684.a, show Nat.fermatNumber 7 = p * q by decide, minFac_semiprime hp hq (by decide)]
  decide
