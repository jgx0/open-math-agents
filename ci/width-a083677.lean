import OMAStatements.S_oeis_a083677
open OMA.S_oeis_a083677
namespace WidthCheck
-- An actual local obstruction other than the one at 3: an entire infinite
-- class of digit widths at the sixth row has the fixed divisor 13.
theorem six_width_obstruction (k j : ℕ) (hw : digitLen k = 6*j+1) : 13 ∣ f 6 k := by
  have fifth : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have hpow : (10 : ZMod 13) ^ digitLen k = 10 := by
    rw [hw, pow_add, pow_mul, show (10 : ZMod 13)^6 = 1 by decide]
    simp
  let step (x q t : ℕ) := (x * (10 ^ digitLen k) + k) * t + q
  have h : f 6 k = step (step (step (step (step 2 3 10) 5 10) 7 10) 11 100) 13 100 := by
    simp only [f, concat10, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, fifth]
    rfl
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [h]
  dsimp only [step]
  push_cast
  rw [hpow]
  calc
    _ = (2030507011013 : ZMod 13) + 101010100100 * (k : ZMod 13) := by ring
    _ = 0 := by
      rw [show (2030507011013 : ZMod 13) = 0 by decide, show (101010100100 : ZMod 13) = 0 by decide]
      simp

end WidthCheck
