import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R3
import Mathlib.Data.Nat.Factorization.Basic

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H3.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H3.R3
-- Credit: @jgx0

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R3.H3 := by
  intro P e
  have h_term_ne : ∀ p : ℕ, 1 + p ^ e p ≠ 0 := fun p => by omega
  have h_prod_ne : ∀ t : Finset ℕ, (∀ p ∈ t, (1 + p ^ e p)) ≠ 0 := 
    fun t => Finset.prod_ne_zero_iff.mpr fun p _ => h_term_ne p
  induction P using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.factorization_mul (h_term_ne a) (h_prod_ne s),
      Finsupp.add_apply, Finset.filter_insert]
    split_ifs with hcond
    · have hdvd : 3 ∣ 1 + a ^ e a := by
        rcases hcond.2 with ⟨m, hm⟩
        rw [hm]
        have hmod : a ^ (2 * m + 1) % 3 = 2 := by
          induction m with
          | zero =>
            simpa using hcond.1
          | succ m ihm =>
            have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
            rw [hidx, pow_succ, pow_succ, Nat.mul_mod, Nat.mul_mod, ihm, hcond.1]
            omega
        exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have h1 : 1 ≤ (1 + a ^ e a).factorization 3 :=
        (Nat.prime_three.dvd_iff_one_le_factorization (h_term_ne a)).mp hdvd
      exact le_trans (Finset.card_insert_le _ _) (by omega)
    · omega
