import OMAStatements.S_oeis_a083677

/-!
# A083677: a bounded wheel versus a large-divisor cover

A row is indexed by i = n-1. On a fixed width its value is B+A*k. H1 is a
bounded local sieve problem. H2 is a covering problem for the remaining
prime divisors on the union of the surviving widths. Each is necessary; no
uniform short-interval assertion about *individual* widths is assumed.
The formal wheel bound concerns extrapolation of a fixed polynomial: it does
not license substituting a separator whose actual decimal width is different.
-/
namespace OMA.R_oeis_a083677_R1

open OMA.S_oeis_a083677

/-- The endpoint is a harmless sentinel: Bertrand puts the next prime at or
before it. In particular the finite scan never needs a guessed search limit. -/
theorem scan_correct (i : ℕ) :
    let P : ℕ → ℕ := Nat.rec 2 fun _ p =>
      (insert (2*p) ((Finset.Ioc p (2*p)).filter Nat.Prime)).min' (Finset.insert_nonempty _ _)
    P i = Nat.nth Nat.Prime i := by
  let S (p : ℕ) := insert (2*p) ((Finset.Ioc p (2*p)).filter Nat.Prime)
  let P : ℕ → ℕ := Nat.rec 2 fun _ p => (S p).min' (Finset.insert_nonempty _ _)
  change P i = _
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i+1)
    have hP : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hQ : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i+1)
    have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    have least (y : ℕ) (hy : y.Prime) (hpy : p < y) : q ≤ y := by
      by_contra! h
      exact (not_le_of_gt hpy) (Nat.le_nth_of_lt_nth_succ h hy)
    obtain ⟨r, hr, hpr, hru⟩ := Nat.exists_prime_lt_and_le_two_mul p hP.ne_zero
    have hu : q ≤ 2*p := (least r hr hpr).trans hru
    change (S (P i)).min' _ = q
    simp only [ih]
    apply (Finset.min'_eq_iff _ _ _).2
    constructor
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hpq, hu⟩, hQ⟩)
    · intro y hy
      rcases Finset.mem_insert.1 hy with h | h
      · simpa only [h] using hu
      · obtain ⟨hI, hy'⟩ := Finset.mem_filter.1 h
        exact least y hy' (Finset.mem_Ioc.1 hI).1

/-- The pair is ordered (constant, slope); k=0 is a one-digit separator. -/
theorem affine_bridge (P : ℕ → ℕ) (hP : ∀ j, P j = Nat.nth Nat.Prime j)
    (i k : ℕ) :
    let C : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
      let p := P (j+1); let t := 10 ^ digitLen p; let d := 10 ^ digitLen k
      (v.1*d*t+p, (v.2*d+1)*t)
    (C i).1 + (C i).2*k = f (i+1) k := by
  let C : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10 ^ digitLen p; let d := 10 ^ digitLen k
    (v.1*d*t+p, (v.2*d+1)*t)
  change (C i).1 + (C i).2*k = _
  induction i with
  | zero => simp [C, f]
  | succ i ih =>
    change (C i).1 * 10^digitLen k * 10^digitLen (P (i+1)) + P (i+1) +
      ((C i).2 * 10^digitLen k + 1) * 10^digitLen (P (i+1)) * k =
      concat10 (concat10 (f (i+1) k) k) (Nat.nth Nat.Prime (i+1))
    rw [← ih, hP]
    unfold concat10
    ring

private theorem concat_mod_three (x y : ℕ) : concat10 x y ≡ x+y [MOD 3] := by
  have h : 10 ≡ 1 [MOD 3] := by decide
  simpa [concat10] using ((h.pow (digitLen y)).mul_left x).add_right y

theorem row_mod_three (i k : ℕ) :
    f (i+1) k ≡ sumFirstPrimes (i+1) + i*k [MOD 3] := by
  induction i with
  | zero => simp [f, sumFirstPrimes, Nat.ModEq]
  | succ i ih =>
    calc
      f (i+1+1) k ≡ concat10 (f (i+1) k) k + Nat.nth Nat.Prime (i+1) [MOD 3] :=
        concat_mod_three _ _
      _ ≡ (sumFirstPrimes (i+1) + i*k + k) + Nat.nth Nat.Prime (i+1) [MOD 3] :=
        ((concat_mod_three _ _).trans (ih.add_right k)).add_right _
      _ = _ := by simp only [sumFirstPrimes, Finset.sum_range_succ, Nat.succ_mul]; ring

/-- Necessity uses just the actual one-digit offsets 0 and 1. -/
theorem exact_three_obstruction (i : ℕ) :
    (∀ k, 3 ∣ f (i+1) k) ↔ (i+1)%3 = 1 ∧ sumFirstPrimes (i+1)%3 = 0 := by
  constructor
  · intro h
    have z := ((row_mod_three i 0).symm.trans (Nat.modEq_zero_iff_dvd.2 (h 0)))
    have u := ((row_mod_three i 1).symm.trans (Nat.modEq_zero_iff_dvd.2 (h 1)))
    simp only [Nat.ModEq, mul_zero, add_zero, mul_one, Nat.zero_mod] at z u
    omega
  · rintro ⟨hi, hs⟩ k
    have hm : i ≡ 0 [MOD 3] := by change i%3 = 0; omega
    have hz : sumFirstPrimes (i+1) ≡ 0 [MOD 3] := hs
    apply Nat.modEq_zero_iff_dvd.1
    exact (row_mod_three i k).trans (by simpa only [zero_mul, zero_add] using hz.add (hm.mul_right k))

/-- In *every* M consecutive extrapolated offsets of a primitive affine
polynomial there is a wheel survivor. Thus arbitrarily many disjoint blocks
supply distinct offsets, even for the factorial wheel. Dirichlet supplies one
unit residue; translation and reduction give the quantitative gap ≤ M. -/
theorem wheel_block {A B M : ℕ} (hA : 0 < A) (hBA : B.Coprime A) (hM : 0 < M) (L : ℕ) :
    ∃ k, L ≤ k ∧ k < L+M ∧ (B+A*k).Coprime M := by
  have hs : B+A*L ≡ B [MOD A] := by simp [Nat.ModEq]
  have hc : (B+A*L).Coprime A := hs.gcd_eq.trans hBA
  obtain ⟨p, hp, hprime, he⟩ := Nat.forall_exists_prime_gt_and_modEq (max M (B+A*L)) hA.ne' hc
  have hMp : M < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hBp : B+A*L ≤ p := (le_max_right _ _).trans hp.le
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hBp).1 he.symm
  have hm : B + A*(L+t%M) ≡ p [MOD M] := by
    rw [ht, Nat.mul_add]
    simpa only [Nat.add_assoc] using ((Nat.mod_modEq t M).mul_left A).add_left (B+A*L)
  refine ⟨L+t%M, by omega, Nat.add_lt_add_left (Nat.mod_lt t hM) L, hm.gcd_eq.trans ?_⟩
  exact hprime.coprime_iff_not_dvd.2 (fun hd => (not_le_of_gt hMp) (Nat.le_of_dvd hM hd))

/-- A prime hit cannot have a systematically obstructed width if 0<A<B. -/
theorem prime_width_primitive {A B k : ℕ} (hA : 0 < A) (hAB : A < B)
    (hp : (B+A*k).Prime) : B.Coprime A := by
  by_contra hn
  obtain ⟨q, hq, hB, hD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hqA := Nat.le_of_dvd hA hD
  have hd : q ∣ B + A*k := dvd_add hB (dvd_mul_of_dvd_left hD k)
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).1 hd
  omega

private theorem step_bounds {a b d t p : ℕ} (hab : a < b) (hd : 0 < d)
    (ht : 0 < t) (hp : 0 < p) :
    (a*d+1)*t < b*d*t+p ∧ 0 < (a*d+1)*t ∧ p < b*d*t+p := by
  have h := Nat.mul_le_mul_right d (show a+1 ≤ b from hab)
  rw [Nat.add_mul, one_mul] at h
  have hh := Nat.mul_le_mul_right t (show a*d+1 ≤ b*d by omega)
  have hpos := Nat.mul_pos (Nat.mul_pos (show 0 < b by omega) hd) ht
  exact ⟨by omega, Nat.mul_pos (Nat.succ_pos _) ht, by omega⟩

/-- The extra local conditions lose no prime hits: after the first prime,
the slope is positive, the constant exceeds both the slope and the last
prime, and a prime hit is a unit modulo the last prime's factorial. -/
theorem local_conditions_necessary (P : ℕ → ℕ) (hp : ∀ j, 0 < P j) (w i k : ℕ) :
    let C : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
      let p := P (j+1); let t := 10^digitLen p; let d := 10^w
      (v.1*d*t+p, (v.2*d+1)*t)
    let v := C (i+1); let x := v.1+v.2*k
    x.Prime → v.1.Coprime v.2 ∧ P (i+1) < x ∧ x.Coprime (P (i+1)).factorial := by
  let C : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10^digitLen p; let d := 10^w
    (v.1*d*t+p, (v.2*d+1)*t)
  have step (j : ℕ) (h : (C j).2 < (C j).1) :
      (C (j+1)).2 < (C (j+1)).1 ∧ 0 < (C (j+1)).2 ∧ P (j+1) < (C (j+1)).1 :=
    step_bounds (d := 10^w) (t := 10^digitLen (P (j+1))) h (by positivity) (by positivity) (hp _)
  have dom (j : ℕ) : (C j).2 < (C j).1 := by
    induction j with
    | zero => decide
    | succ j ih => exact (step j ih).1
  obtain ⟨hd, ha, hlast⟩ := step i (dom i)
  intro hx
  have hlt : P (i+1) < (C (i+1)).1 + (C (i+1)).2*k := by omega
  exact ⟨prime_width_primitive ha hd hx, hlt, hx.coprime_factorial_of_lt hlt⟩

private theorem prime_mem_product {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (hs : ∀ r ∈ xs, Nat.Prime r) (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons a as ih =>
    rcases hq.dvd_mul.mp (show q ∣ a*as.prod from hd) with h | h
    · exact List.mem_cons.2 (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hs a (by simp))).1 h))
    · exact List.mem_cons.2 (Or.inr (ih (fun r hr => hs r (List.mem_cons_of_mem _ hr)) h))

/-- One node of a Lucas/Pratt certificate; all modular powering below is
binary, never trial division up to the square root of a concatenation. -/
private theorem lucas_node (p g : ℕ) (xs : List ℕ) (hf : xs.prod = p-1)
    (hp : ∀ r ∈ xs, Nat.Prime r)
    (h1 : npowBinRec (p-1) (g : ZMod p) = 1)
    (hd : xs.all (fun r => decide (npowBinRec ((p-1)/r) (g : ZMod p) ≠ 1)) = true) : p.Prime := by
  have bin (e : ℕ) : npowBinRec e (g : ZMod p) = (g : ZMod p)^e := by
    induction e with
    | zero => simp only [npowBinRec_zero, pow_zero]
    | succ e ih => rw [npowBinRec_succ, pow_succ, ih]
  apply lucas_primality p (g : ZMod p) ((bin _).symm.trans h1)
  intro q hq hdiv
  rw [← hf] at hdiv
  rw [← bin]
  exact of_decide_eq_true (List.all_eq_true.mp hd q (prime_mem_product hq xs hp hdiv))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_216877 : Nat.Prime 216877 := by
  apply lucas_node 216877 2 [2, 2, 3, 11, 31, 53]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_243157 : Nat.Prime 243157 := by
  apply lucas_node 243157 5 [2, 2, 3, 23, 881]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_294383 : Nat.Prime 294383 := by
  apply lucas_node 294383 5 [2, 11, 13381]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_410243 : Nat.Prime 410243 := by
  apply lucas_node 410243 2 [2, 7, 29303]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_550691 : Nat.Prime 550691 := by
  apply lucas_node 550691 7 [2, 5, 7, 7867]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_645877 : Nat.Prime 645877 := by
  apply lucas_node 645877 2 [2, 2, 3, 3, 7, 11, 233]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_740141 : Nat.Prime 740141 := by
  apply lucas_node 740141 3 [2, 2, 5, 23, 1609]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_2131517 : Nat.Prime 2131517 := by
  apply lucas_node 2131517 2 [2, 2, 151, 3529]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_2945851 : Nat.Prime 2945851 := by
  apply lucas_node 2945851 2 [2, 3, 5, 5, 41, 479]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_3725933 : Nat.Prime 3725933 := by
  apply lucas_node 3725933 2 [2, 2, 7, 133069]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_3835343 : Nat.Prime 3835343 := by
  apply lucas_node 3835343 5 [2, 7, 23, 43, 277]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_3872101 : Nat.Prime 3872101 := by
  apply lucas_node 3872101 2 [2, 2, 3, 5, 5, 12907]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_4440847 : Nat.Prime 4440847 := by
  apply lucas_node 4440847 5 [2, 3, 740141]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> first | exact pr_740141 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_4688087 : Nat.Prime 4688087 := by
  apply lucas_node 4688087 5 [2, 13, 180311]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_15501049 : Nat.Prime 15501049 := by
  apply lucas_node 15501049 13 [2, 2, 2, 3, 645877]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_645877 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_18244591 : Nat.Prime 18244591 := by
  apply lucas_node 18244591 3 [2, 3, 5, 7, 13, 41, 163]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_22975471 : Nat.Prime 22975471 := by
  apply lucas_node 22975471 15 [2, 3, 3, 5, 7, 36469]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_64300429 : Nat.Prime 64300429 := by
  apply lucas_node 64300429 11 [2, 2, 3, 3, 103, 17341]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_124961017 : Nat.Prime 124961017 := by
  apply lucas_node 124961017 10 [2, 2, 2, 3, 17, 163, 1879]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_202256377 : Nat.Prime 202256377 := by
  apply lucas_node 202256377 10 [2, 2, 2, 3, 7, 173, 6959]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_333010423 : Nat.Prime 333010423 := by
  apply lucas_node 333010423 3 [2, 3, 3, 23, 29, 27737]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_677359261 : Nat.Prime 677359261 := by
  apply lucas_node 677359261 2 [2, 2, 3, 3, 3, 3, 5, 317, 1319]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_2434547411 : Nat.Prime 2434547411 := by
  apply lucas_node 2434547411 2 [2, 5, 827, 294383]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | exact pr_294383 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_4140895541 : Nat.Prime 4140895541 := by
  apply lucas_node 4140895541 3 [2, 2, 5, 8563, 24179]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_5582844847 : Nat.Prime 5582844847 := by
  apply lucas_node 5582844847 3 [2, 3, 3, 17, 18244591]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_18244591 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_6093004201 : Nat.Prime 6093004201 := by
  apply lucas_node 6093004201 13 [2, 2, 2, 3, 5, 5, 709, 14323]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_26013616451 : Nat.Prime 26013616451 := by
  apply lucas_node 26013616451 7 [2, 5, 5, 41, 389, 32621]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_37157777563 : Nat.Prime 37157777563 := by
  apply lucas_node 37157777563 3 [2, 3, 1321, 4688087]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | exact pr_4688087 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_69787548569 : Nat.Prime 69787548569 := by
  apply lucas_node 69787548569 3 [2, 2, 2, 19, 29, 73, 216877]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_216877 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_152263293011 : Nat.Prime 152263293011 := by
  apply lucas_node 152263293011 2 [2, 5, 107, 113, 409, 3079]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_211964683097 : Nat.Prime 211964683097 := by
  apply lucas_node 211964683097 3 [2, 2, 2, 131, 202256377]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_202256377 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_49290645378691 : Nat.Prime 49290645378691 := by
  apply lucas_node 49290645378691 2 [2, 3, 3, 3, 5, 47147, 3872101]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3872101 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_2554418389560179 : Nat.Prime 2554418389560179 := by
  apply lucas_node 2554418389560179 2 [2, 3835343, 333010423]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> first | exact pr_3835343 | exact pr_333010423 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_34816649708728001 : Nat.Prime 34816649708728001 := by
  apply lucas_node 34816649708728001 3 [2, 2, 2, 2, 2, 2, 5, 5, 5, 1051, 4140895541]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4140895541 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_102273660632558279 : Nat.Prime 102273660632558279 := by
  apply lucas_node 102273660632558279 7 [2, 17, 4440847, 677359261]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | exact pr_4440847 | exact pr_677359261 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_210310510710111013 : Nat.Prime 210310510710111013 := by
  apply lucas_node 210310510710111013 2 [2, 2, 3, 3, 3, 9187, 211964683097]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_211964683097 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_1667896858324146059 : Nat.Prime 1667896858324146059 := by
  apply lucas_node 1667896858324146059 2 [2, 7, 2417, 49290645378691]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | exact pr_49290645378691 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_3133498473785520091 : Nat.Prime 3133498473785520091 := by
  apply lucas_node 3133498473785520091 2 [2, 3, 3, 5, 34816649708728001]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_34816649708728001 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_3840879570454786537 : Nat.Prime 3840879570454786537 := by
  apply lucas_node 3840879570454786537 5 [2, 2, 2, 3, 3, 563, 15551, 6093004201]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6093004201 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_37601981685426241093 : Nat.Prime 37601981685426241093 := by
  apply lucas_node 37601981685426241093 2 [2, 2, 3, 3133498473785520091]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | exact pr_3133498473785520091 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_2030507011013017019023 : Nat.Prime 2030507011013017019023 := by
  apply lucas_node 2030507011013017019023 7 [2, 3, 3, 3, 37601981685426241093]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_37601981685426241093 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_2383385387381138133817 : Nat.Prime 2383385387381138133817 := by
  apply lucas_node 2383385387381138133817 5 [2, 2, 2, 3, 971, 102273660632558279]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_102273660632558279 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_12742514238915203284723 : Nat.Prime 12742514238915203284723 := by
  apply lucas_node 12742514238915203284723 5 [2, 3, 73, 79, 5441, 2945851, 22975471]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2945851 | exact pr_22975471 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_26536556576511651365176519 : Nat.Prime 26536556576511651365176519 := by
  apply lucas_node 26536556576511651365176519 3 [2, 3, 3, 3, 269, 58207, 138923, 410243, 550691]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_410243 | exact pr_550691 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_10150212550318787575637770696517153 : Nat.Prime 10150212550318787575637770696517153 := by
  apply lucas_node 10150212550318787575637770696517153 3 [2, 2, 2, 2, 2, 227, 3463, 9221, 11393, 3840879570454786537]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3840879570454786537 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_298965616456165975145525571839854871 : Nat.Prime 298965616456165975145525571839854871 := by
  apply lucas_node 298965616456165975145525571839854871 7 [2, 5, 7, 2593, 10007, 12917, 12742514238915203284723]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_12742514238915203284723 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_2333537311313317319323329331337341343347 : Nat.Prime 2333537311313317319323329331337341343347 := by
  apply lucas_node 2333537311313317319323329331337341343347 2 [2, 3, 3, 3, 19, 31, 67, 17669, 37157777563, 1667896858324146059]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_37157777563 | exact pr_1667896858324146059 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_282382582782118213821782198223822982318237 : Nat.Prime 282382582782118213821782198223822982318237 := by
  apply lucas_node 282382582782118213821782198223822982318237 5 [2, 2, 3, 3, 31, 1523, 243157, 64300429, 69787548569, 152263293011]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_243157 | exact pr_64300429 | exact pr_69787548569 | exact pr_152263293011 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_2513515517511151135117511951235129513151375141 : Nat.Prime 2513515517511151135117511951235129513151375141 := by
  apply lucas_node 2513515517511151135117511951235129513151375141 2 [2, 2, 3, 5, 1783, 4129, 25741, 15501049, 5582844847, 2554418389560179]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_15501049 | exact pr_5582844847 | exact pr_2554418389560179 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_230033005300730011300133001730019300233002930031 : Nat.Prime 230033005300730011300133001730019300233002930031 := by
  apply lucas_node 230033005300730011300133001730019300233002930031 6 [2, 3, 3, 5, 19, 3557, 3725933, 10150212550318787575637770696517153]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3725933 | exact pr_10150212550318787575637770696517153 | decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pr_219731975197719711197131971719719197231972919731197371974119743 : Nat.Prime 219731975197719711197131971719719197231972919731197371974119743 := by
  apply lucas_node 219731975197719711197131971719719197231972919731197371974119743 6 [2, 3, 241, 156361, 124961017, 26013616451, 298965616456165975145525571839854871]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_124961017 | exact pr_26013616451 | exact pr_298965616456165975145525571839854871 | decide +kernel
  · decide +kernel
  · decide +kernel

/-- Explicit separators for every eligible row through 16. Lucas certificates
above verify the nontrivial prime values. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem finite_bound (i : ℕ) (hi : i < 16) (h3 : i+1 ≠ 3)
    (hx : ¬ ((i+1)%3 = 1 ∧ sumFirstPrimes (i+1)%3 = 0)) :
    ∃ k < (i+1)*Nat.nth Nat.Prime i, Nat.Prime (f (i+1) k) := by
  have p0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_count (by decide : Nat.Prime 2)
  have p1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_count (by decide : Nat.Prime 3)
  have p2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_count (by decide : Nat.Prime 5)
  have p3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_count (by decide : Nat.Prime 7)
  have p4 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_count (by decide : Nat.Prime 11)
  have p5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have p6 : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (by decide : Nat.Prime 17)
  have p7 : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (by decide : Nat.Prime 19)
  have p8 : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (by decide : Nat.Prime 23)
  have p9 : Nat.nth Nat.Prime 9 = 29 := Nat.nth_count (by decide : Nat.Prime 29)
  have p10 : Nat.nth Nat.Prime 10 = 31 := Nat.nth_count (by decide : Nat.Prime 31)
  have p11 : Nat.nth Nat.Prime 11 = 37 := Nat.nth_count (by decide : Nat.Prime 37)
  have p12 : Nat.nth Nat.Prime 12 = 41 := Nat.nth_count (by decide : Nat.Prime 41)
  have p13 : Nat.nth Nat.Prime 13 = 43 := Nat.nth_count (by decide : Nat.Prime 43)
  have p14 : Nat.nth Nat.Prime 14 = 47 := Nat.nth_count (by decide : Nat.Prime 47)
  have p15 : Nat.nth Nat.Prime 15 = 53 := Nat.nth_count (by decide : Nat.Prime 53)
  interval_cases i
  · refine ⟨0, by rw [p0]; decide, ?_⟩
    have eq : f (0+1) 0 = 2 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    decide
  · refine ⟨2, by rw [p1]; decide, ?_⟩
    have eq : f (1+1) 2 = 223 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    decide
  · exact (h3 rfl).elim
  · refine ⟨1, by rw [p3]; decide, ?_⟩
    have eq : f (3+1) 1 = 2131517 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_2131517
  · refine ⟨4, by rw [p4]; decide, ?_⟩
    have eq : f (4+1) 4 = 2434547411 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_2434547411
  · refine ⟨10, by rw [p5]; decide, ?_⟩
    have eq : f (5+1) 10 = 210310510710111013 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_210310510710111013
  · refine ⟨38, by rw [p6]; decide, ?_⟩
    have eq : f (6+1) 38 = 2383385387381138133817 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_2383385387381138133817
  · refine ⟨65, by rw [p7]; decide, ?_⟩
    have eq : f (7+1) 65 = 26536556576511651365176519 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_26536556576511651365176519
  · refine ⟨0, by rw [p8]; decide, ?_⟩
    have eq : f (8+1) 0 = 2030507011013017019023 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_2030507011013017019023
  · apply False.elim
    apply hx
    constructor
    · decide
    · simp only [sumFirstPrimes, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
  · refine ⟨300, by rw [p10]; decide, ?_⟩
    have eq : f (10+1) 300 = 230033005300730011300133001730019300233002930031 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_230033005300730011300133001730019300233002930031
  · refine ⟨82, by rw [p11]; decide, ?_⟩
    have eq : f (11+1) 82 = 282382582782118213821782198223822982318237 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_282382582782118213821782198223822982318237
  · refine ⟨51, by rw [p12]; decide, ?_⟩
    have eq : f (12+1) 51 = 2513515517511151135117511951235129513151375141 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_2513515517511151135117511951235129513151375141
  · refine ⟨197, by rw [p13]; decide, ?_⟩
    have eq : f (13+1) 197 = 219731975197719711197131971719719197231972919731197371974119743 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_219731975197719711197131971719719197231972919731197371974119743
  · refine ⟨3, by rw [p14]; decide, ?_⟩
    have eq : f (14+1) 3 = 2333537311313317319323329331337341343347 := by
      simp only [f, concat10, Nat.reduceAdd, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel
    rw [eq]
    exact pr_2333537311313317319323329331337341343347
  · apply False.elim
    apply hx
    constructor
    · decide
    · simp only [sumFirstPrimes, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> decide +kernel

-- An actual local obstruction other than the one at 3: an entire infinite
-- class of digit widths at the sixth row has the fixed divisor 13.
theorem six_width_obstruction (k j : ℕ) (hw : digitLen k = 6*j+1) : 13 ∣ f 6 k := by
  have fifth : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have hpow : (10 : ZMod 13) ^ digitLen k = 10 := by
    rw [hw, pow_add, pow_mul, show (10 : ZMod 13)^6 = 1 by decide]
    simp
  let step (x q t : ℕ) := (x * (10 ^ digitLen k) + k) * t + q
  have h : f 6 k = step (step (step (step (step 2 3 10) 5 10) 7 10) 11 100) 13 100 := by
    simp only [f, concat10, Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, fifth] <;> rfl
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

/-- A finite local computation: there is a legal offset on a primitive width
with no prime divisor at most the last appended prime. -/
def H1 : Prop :=
  let P : ℕ → ℕ := Nat.rec 2 fun _ p =>
    (insert (2*p) ((Finset.Ioc p (2*p)).filter Nat.Prime)).min' (Finset.insert_nonempty _ _)
  let C (w : ℕ) : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10^digitLen p; let d := 10^w
    (v.1*d*t+p, (v.2*d+1)*t)
  let V (i k : ℕ) := (C (digitLen k) i).1 + (C (digitLen k) i).2*k
  let S (i : ℕ) := (Finset.range ((i+1)*P i)).filter fun k =>
    let v := C (digitLen k) i
    v.1.Coprime v.2 ∧ P i < V i k ∧ (V i k).Coprime (P i).factorial
  ∀ i : ℕ, 16 ≤ i → ¬ ((i+1)%3 = 1 ∧ (∑ j ∈ Finset.range (i+1), P j)%3 = 0) →
    (S i).Nonempty

/-- On any locally populated eligible row, no finite family of tail primes
covers the survivors by their proper-small-factor residue classes. In
particular it is the union of all legal widths that matters. -/
def H2 : Prop :=
  let P : ℕ → ℕ := Nat.rec 2 fun _ p =>
    (insert (2*p) ((Finset.Ioc p (2*p)).filter Nat.Prime)).min' (Finset.insert_nonempty _ _)
  let C (w : ℕ) : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10^digitLen p; let d := 10^w
    (v.1*d*t+p, (v.2*d+1)*t)
  let V (i k : ℕ) := (C (digitLen k) i).1 + (C (digitLen k) i).2*k
  let S (i : ℕ) := (Finset.range ((i+1)*P i)).filter fun k =>
    let v := C (digitLen k) i
    v.1.Coprime v.2 ∧ P i < V i k ∧ (V i k).Coprime (P i).factorial
  ∀ i : ℕ, 16 ≤ i → ¬ ((i+1)%3 = 1 ∧ (∑ j ∈ Finset.range (i+1), P j)%3 = 0) →
    (S i).Nonempty → ¬ ∃ Q : Finset ℕ,
      (∀ q ∈ Q, P i < q ∧ q.Prime) ∧
      ∀ k ∈ S i, ∃ q ∈ Q, q^2 ≤ V i k ∧ q ∣ V i k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083677.main := by
  intro h1 h2 n hn h3 hx
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change ∃ k < (i+1)*Nat.nth Nat.Prime i, Nat.Prime (f (i+1) k)
  by_cases hsmall : i < 16
  · exact finite_bound i hsmall h3 hx
  let P : ℕ → ℕ := Nat.rec 2 fun _ p =>
    (insert (2*p) ((Finset.Ioc p (2*p)).filter Nat.Prime)).min' (Finset.insert_nonempty _ _)
  let C (w : ℕ) : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10^digitLen p; let d := 10^w
    (v.1*d*t+p, (v.2*d+1)*t)
  let V (i k : ℕ) := (C (digitLen k) i).1 + (C (digitLen k) i).2*k
  let S (i : ℕ) := (Finset.range ((i+1)*P i)).filter fun k =>
    let v := C (digitLen k) i
    v.1.Coprime v.2 ∧ P i < V i k ∧ (V i k).Coprime (P i).factorial
  have hP (j : ℕ) : P j = Nat.nth Nat.Prime j := scan_correct j
  have hv (j k : ℕ) : V j k = f (j+1) k := affine_bridge P hP j k
  have he : ¬ ((i+1)%3 = 1 ∧ (∑ j ∈ Finset.range (i+1), P j)%3 = 0) := by
    simpa only [hP, sumFirstPrimes] using hx
  have hi : 16 ≤ i := by omega
  have hS : (S i).Nonempty := h1 i hi he
  have hNC := h2 i hi he hS
  by_contra hnone
  apply hNC
  let q (k : ℕ) := (V i k).minFac
  let Q := (S i).image q
  have facts (k : ℕ) (hk : k ∈ S i) :
      P i < q k ∧ (q k).Prime ∧ (q k)^2 ≤ V i k ∧ q k ∣ V i k := by
    have hmem := Finset.mem_filter.mp hk
    have hb : k < (i+1)*P i := Finset.mem_range.mp hmem.1
    have hp0 : (P i).Prime := by
      rw [hP]; exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hv1 : 1 < V i k := hp0.one_lt.trans hmem.2.2.1
    have hnp : ¬ (V i k).Prime := fun hp => hnone ⟨k, by simpa only [hP] using hb, hv i k ▸ hp⟩
    exact ⟨(Nat.coprime_factorial_iff hv1.ne').1 hmem.2.2.2,
      Nat.minFac_prime hv1.ne', Nat.minFac_sq_le_self (by omega) hnp, Nat.minFac_dvd _⟩
  refine ⟨Q, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(facts k hk).1, (facts k hk).2.1⟩
  · intro k hk
    exact ⟨q k, Finset.mem_image_of_mem q hk, (facts k hk).2.2⟩

end OMA.R_oeis_a083677_R1
