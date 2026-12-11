import Mathlib

/-!
# Saṅkalita: sums of powers in the *Yuktibhāṣā*

Jyeṣṭhadeva's *Yuktibhāṣā* (Malayalam, c. 1530), chapter 6, needs to know how big the sum

  `1ᵏ + 2ᵏ + ⋯ + nᵏ`

is when `n` is very large. He calls such a sum a *saṅkalita* (literally "summation"). His
answer, reached by an argument that builds each power from the one below it, is that it is
close to `nᵏ⁺¹ / (k+1)`. This is the step that later turns a sum of very many very small
pieces of the circle into the terms `1, 1/3, 1/5, …` of Mādhava's series.

He also uses *vāra-saṅkalita*, "repeated summation": add up `1, 2, …, n`; then add up those
partial sums; and so on, `r` times. That is the sum that, in modern terms, gives a
binomial coefficient.

This file proves both, with explicit bounds that hold for every `n`, not only in the limit.

## Main results

* `sankalita_lower`, `sankalita_upper`:
  `nᵏ⁺¹/(k+1) ≤ 1ᵏ + 2ᵏ + ⋯ + nᵏ ≤ nᵏ⁺¹/(k+1) + nᵏ` for every `n` and `k`.
* `sankalita_div_bounds`: hence, for `n ≥ 1`, the ratio `(1ᵏ + ⋯ + nᵏ)/nᵏ⁺¹` lies between
  `1/(k+1)` and `1/(k+1) + 1/n`.
* `tendsto_sankalita`: the ratio tends to `1/(k+1)`.
* `varaSankalita_eq_choose`: repeated summation `r` times gives the binomial coefficient
  `(n + r).choose (r + 1)`.
* `tendsto_varaSankalita`: and `varaSankalita r n / nʳ⁺¹ → 1/(r+1)!`.

The result is the text's; the proof is not. The bounds are proved here by a modern route: each
difference `(i+1)ᵏ⁺¹ − iᵏ⁺¹` is compared with `(k+1)` copies of a `k`-th power, and the
comparisons are added up (telescoping). The *Yuktibhāṣā* argues by recursion on the power instead:
`n·S⁽ᵏ⁻¹⁾(n) − S⁽ᵏ⁾(n)` is the sum of the lower sums `S⁽ᵏ⁻¹⁾(1) + ⋯ + S⁽ᵏ⁻¹⁾(n−1)`, which is
about `S⁽ᵏ⁾(n)/k`, so that `S⁽ᵏ⁾(n) ≈ nᵏ⁺¹/(k+1)`. That argument is not formalised here.
-/

namespace Yukti.Yuktibhasa

open Finset Filter Topology

/-- The *saṅkalita* of the `k`-th powers: `1ᵏ + 2ᵏ + ⋯ + nᵏ`, as a real number.
(Indexed as `∑ i < n, (i+1)ᵏ`, so that `sankalita k 0 = 0`.) -/
noncomputable def sankalita (k n : ℕ) : ℝ := ∑ i ∈ range n, ((i : ℝ) + 1) ^ k

@[simp] lemma sankalita_zero (k : ℕ) : sankalita k 0 = 0 := by simp [sankalita]

lemma sankalita_succ (k n : ℕ) : sankalita k (n + 1) = sankalita k n + ((n : ℝ) + 1) ^ k := by
  simp [sankalita, sum_range_succ]

/-- The key comparison, one step at a time: for `a ≥ 0`,
`(k+1)·aᵏ ≤ (a+1)ᵏ⁺¹ − aᵏ⁺¹ ≤ (k+1)·(a+1)ᵏ`. -/
lemma pow_succ_sub_pow_bounds {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    ((k : ℝ) + 1) * a ^ k ≤ (a + 1) ^ (k + 1) - a ^ (k + 1) ∧
      (a + 1) ^ (k + 1) - a ^ (k + 1) ≤ ((k : ℝ) + 1) * (a + 1) ^ k := by
  have hgeom := geom_sum₂_mul (a + 1) a (k + 1)
  simp only [add_sub_cancel_left, mul_one] at hgeom
  rw [← hgeom]
  constructor
  · calc ((k : ℝ) + 1) * a ^ k = ∑ _i ∈ range (k + 1), a ^ k := by simp
      _ ≤ ∑ i ∈ range (k + 1), (a + 1) ^ i * a ^ (k + 1 - 1 - i) := by
        apply sum_le_sum
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        calc a ^ k = a ^ i * a ^ (k + 1 - 1 - i) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ (a + 1) ^ i * a ^ (k + 1 - 1 - i) := by
              gcongr; linarith
  · calc ∑ i ∈ range (k + 1), (a + 1) ^ i * a ^ (k + 1 - 1 - i)
        ≤ ∑ _i ∈ range (k + 1), (a + 1) ^ k := by
          apply sum_le_sum
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
          calc (a + 1) ^ i * a ^ (k + 1 - 1 - i) ≤ (a + 1) ^ i * (a + 1) ^ (k + 1 - 1 - i) := by
                gcongr; linarith
            _ = (a + 1) ^ k := by rw [← pow_add]; congr 1; omega
      _ = ((k : ℝ) + 1) * (a + 1) ^ k := by simp

/-- **Saṅkalita, lower bound.** For every `n` and `k`,
`nᵏ⁺¹ / (k+1) ≤ 1ᵏ + 2ᵏ + ⋯ + nᵏ`. -/
theorem sankalita_lower (k n : ℕ) : (n : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ≤ sankalita k n := by
  rw [div_le_iff₀ (by positivity)]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (pow_succ_sub_pow_bounds (Nat.cast_nonneg n) k).2
    rw [sankalita_succ]
    push_cast
    nlinarith

/-- **Saṅkalita, upper bound.** For every `n` and `k`,
`1ᵏ + 2ᵏ + ⋯ + nᵏ ≤ nᵏ⁺¹ / (k+1) + nᵏ`. -/
theorem sankalita_upper (k n : ℕ) :
    sankalita k n ≤ (n : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (n : ℝ) ^ k := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  suffices h : ((k : ℝ) + 1) * (sankalita k n - (n : ℝ) ^ k) ≤ (n : ℝ) ^ (k + 1) by
    rw [div_add' _ _ _ hk.ne', le_div_iff₀ hk]
    nlinarith
  induction n with
  | zero =>
    simp only [sankalita_zero, CharP.cast_eq_zero, zero_sub]
    have : (0 : ℝ) ≤ 0 ^ k := pow_nonneg le_rfl k
    rw [zero_pow (Nat.succ_ne_zero k)]
    nlinarith
  | succ n ih =>
    have h := (pow_succ_sub_pow_bounds (Nat.cast_nonneg n) k).1
    rw [sankalita_succ]
    push_cast
    nlinarith

/-- For `n ≥ 1`, the ratio `(1ᵏ + 2ᵏ + ⋯ + nᵏ) / nᵏ⁺¹` lies between `1/(k+1)` and
`1/(k+1) + 1/n`. -/
theorem sankalita_div_bounds (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 / ((k : ℝ) + 1) ≤ sankalita k n / (n : ℝ) ^ (k + 1) ∧
      sankalita k n / (n : ℝ) ^ (k + 1) ≤ 1 / ((k : ℝ) + 1) + 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
  constructor
  · rw [le_div_iff₀ hpow]
    have := sankalita_lower k n
    calc 1 / ((k : ℝ) + 1) * (n : ℝ) ^ (k + 1) = (n : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by ring
      _ ≤ sankalita k n := this
  · rw [div_le_iff₀ hpow]
    have := sankalita_upper k n
    calc sankalita k n ≤ (n : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (n : ℝ) ^ k := this
      _ = (1 / ((k : ℝ) + 1) + 1 / n) * (n : ℝ) ^ (k + 1) := by
        field_simp
        ring

/-- **Saṅkalita, in the limit.** `(1ᵏ + 2ᵏ + ⋯ + nᵏ) / nᵏ⁺¹ → 1/(k+1)` as `n → ∞`.
This is the fact the *Yuktibhāṣā* uses to turn sums of powers into the fractions
`1, 1/3, 1/5, …`. -/
theorem tendsto_sankalita (k : ℕ) :
    Tendsto (fun n : ℕ => sankalita k n / (n : ℝ) ^ (k + 1)) atTop
      (𝓝 (1 / ((k : ℝ) + 1))) := by
  have hup : Tendsto (fun n : ℕ => 1 / ((k : ℝ) + 1) + 1 / (n : ℝ)) atTop
      (𝓝 (1 / ((k : ℝ) + 1) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using (sankalita_div_bounds k hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (sankalita_div_bounds k hn).2

/-! ## Vāra-saṅkalita: repeated summation -/

/-- *Vāra-saṅkalita*, repeated summation. `varaSankalita 0 n = n` (the count `1 + 1 + ⋯ + 1`),
and `varaSankalita (r+1) n` adds up `varaSankalita r i` for `i = 1, …, n`.
So `varaSankalita 1 n = 1 + 2 + ⋯ + n`, `varaSankalita 2 n` sums those triangular numbers,
and so on. -/
def varaSankalita : ℕ → ℕ → ℕ
  | 0, n => n
  | r + 1, n => ∑ i ∈ range n, varaSankalita r (i + 1)

/-- **Repeated summation is a binomial coefficient.** Summing `r` times gives
`(n + r).choose (r + 1)`, i.e. `n (n+1) ⋯ (n+r) / (r+1)!`. -/
theorem varaSankalita_eq_choose (r n : ℕ) : varaSankalita r n = (n + r).choose (r + 1) := by
  induction r generalizing n with
  | zero => simp [varaSankalita]
  | succ r ih =>
    simp only [varaSankalita, ih]
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [sum_range_succ, ihn]
      have e1 : n + 1 + (r + 1) = (n + r + 1) + 1 := by ring
      have e2 : n + 1 + r = n + r + 1 := by ring
      rw [e1, e2, Nat.choose_succ_succ (n + r + 1) (r + 1)]
      have e3 : n + (r + 1) = n + r + 1 := by ring
      rw [e3, add_comm]

/-- **Repeated summation, in the limit.** `varaSankalita r n / nʳ⁺¹ → 1/(r+1)!`:
summing `r` times behaves like `nʳ⁺¹/(r+1)!` for large `n`. -/
theorem tendsto_varaSankalita (r : ℕ) :
    Tendsto (fun n : ℕ => (varaSankalita r n : ℝ) / (n : ℝ) ^ (r + 1)) atTop
      (𝓝 (1 / ((r + 1).factorial : ℝ))) := by
  have hf : (0 : ℝ) < ((r + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  -- upper envelope: (1 + r/n)^(r+1) / (r+1)!
  have hup : Tendsto (fun n : ℕ => (1 + (r : ℝ) / n) ^ (r + 1) / ((r + 1).factorial : ℝ)) atTop
      (𝓝 ((1 + 0) ^ (r + 1) / ((r + 1).factorial : ℝ))) :=
    ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ))).pow _).div_const _
  rw [add_zero, one_pow] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlow := Nat.pow_le_choose (α := ℝ) (r + 1) (n + r)
    have e : n + r + 1 - (r + 1) = n := by omega
    rw [e] at hlow
    rw [varaSankalita_eq_choose, le_div_iff₀ (by positivity)]
    calc 1 / ((r + 1).factorial : ℝ) * (n : ℝ) ^ (r + 1)
        = ((n : ℕ) : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) := by ring
      _ ≤ _ := hlow
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hupb := Nat.choose_le_pow_div (α := ℝ) (r + 1) (n + r)
    rw [varaSankalita_eq_choose, div_le_iff₀ (by positivity)]
    calc ((n + r).choose (r + 1) : ℝ) ≤ ((n + r : ℕ) : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) :=
          hupb
      _ = (1 + (r : ℝ) / n) ^ (r + 1) / ((r + 1).factorial : ℝ) * (n : ℝ) ^ (r + 1) := by
        push_cast
        field_simp
        rw [← mul_pow, div_mul_cancel₀ _ hn'.ne']

end Yukti.Yuktibhasa
