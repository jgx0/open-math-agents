import OMAStatements.S_oeis_a001043

namespace OMA.R_oeis_a001043_R2

open OMA.S_oeis_a001043

-- Avoiding every finite forbidden set is equivalent to working above any cutoff.
def H1 : Prop := ∀ m : ℕ, 0 < m → Even m → ∀ (k : ℕ) (F : Finset ℕ),
  ∃ D : Finset ℕ, Disjoint F D ∧
    (∀ d ∈ D, 0 < d ∧ ∃ j : ℕ, d = primeBlockSum m j) ∧
    (∑ d ∈ D, (1 : ℚ) / (d : ℚ)) = 1 / (k.factorial : ℚ)

def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → ∀ (k : ℕ) (F : Finset ℕ),
  ∃ D : Finset ℕ, Disjoint F D ∧
    (∀ d ∈ D, 0 < d ∧ ∃ j : ℕ, d = primeBlockSum m j) ∧
    (∑ d ∈ D, (1 : ℚ) / (d : ℚ)) =
      1 / ((∏ i ∈ Finset.range (k + 1), (2 * i + 1) : ℕ) : ℚ)

lemma copies {m : ℕ} {u : ℚ}
    (h : ∀ F : Finset ℕ, ∃ D : Finset ℕ, Disjoint F D ∧
      (∀ d ∈ D, 0 < d ∧ ∃ j : ℕ, d = primeBlockSum m j) ∧
      (∑ d ∈ D, (1 : ℚ) / (d : ℚ)) = u) (n : ℕ) :
    HasPrimeBlockExpansion m ((n : ℚ) * u) := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨A, hA, hsumA⟩ := ih
    obtain ⟨D, hdisj, hD, hsumD⟩ := h A
    refine ⟨A ∪ D, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with ha | hb
      · exact hA d ha
      · exact hD d hb
    · rw [Finset.sum_union hdisj, hsumA, hsumD, Nat.cast_succ, add_mul, one_mul]

lemma of_multiple {m a b K : ℕ} (hb : 0 < b) (hK : 0 < K) (hdiv : b ∣ K)
    (h : ∀ F : Finset ℕ, ∃ D : Finset ℕ, Disjoint F D ∧
      (∀ d ∈ D, 0 < d ∧ ∃ j : ℕ, d = primeBlockSum m j) ∧
      (∑ d ∈ D, (1 : ℚ) / (d : ℚ)) = 1 / (K : ℚ)) :
    HasPrimeBlockExpansion m ((a : ℚ) / (b : ℚ)) := by
  obtain ⟨t, ht⟩ := hdiv
  have ht0 : t ≠ 0 := by
    intro hz
    simp [ht, hz] at hK
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht0
  have heq : ((a * t : ℕ) : ℚ) * (1 / (K : ℚ)) = (a : ℚ) / (b : ℚ) := by
    rw [ht]
    push_cast
    field_simp [hb', ht'] <;> ring
  rw [← heq]
  exact copies h (a * t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001043.main := by
  intro evenUnits oddUnits
  constructor
  · intro m hm em q hq
    have hc : 0 ≤ q.num := Rat.num_nonneg.mpr hq.le
    have hcast : (q.num.toNat : ℚ) = (q.num : ℚ) := by
      calc
        (q.num.toNat : ℚ) = ((q.num.toNat : ℤ) : ℚ) := by simp
        _ = (q.num : ℚ) := by rw [Int.toNat_of_nonneg hc]
    have hx := of_multiple (a := q.num.toNat) q.den_pos (Nat.factorial_pos q.den)
      (Nat.dvd_factorial q.den_pos (le_refl q.den)) (evenUnits m hm em q.den)
    simpa only [hcast, Rat.num_div_den] using hx
  · intro m hm om a b _ha hb ob
    obtain ⟨j, hj⟩ := ob
    have he : b = 2 * j + 1 := by omega
    let K := ∏ i ∈ Finset.range (j + 1), (2 * i + 1)
    have hK : 0 < K := Finset.prod_pos fun i _ => by positivity
    have hdiv : b ∣ K := by
      rw [he]
      exact Finset.dvd_prod_of_mem (fun i : ℕ => 2 * i + 1)
        (Finset.mem_range.mpr (Nat.lt_succ_self j))
    exact of_multiple hb hK hdiv (oddUnits m hm om j)

end OMA.R_oeis_a001043_R2
