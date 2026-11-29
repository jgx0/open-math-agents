import OMAStatements.S_oeis_a385525

/- A shortest equal-length walk on the cubic lattice (OEIS A385525).
The construction and the lower bound use the same invariant: the multiset
of absolute coordinate magnitudes of an edge. -/

namespace WalkProof

open OMA.S_oeis_a385525
open scoped BigOperators

/-- The size of the fiber of `natAbs` over `k` in one row. -/
def magCount {d : ℕ} (x : Fin d → ℤ) (k : ℕ) : ℕ :=
  Fintype.card {j : Fin d // (x j).natAbs = k}

theorem magCount_eq_sum {d : ℕ} (x : Fin d → ℤ) (k : ℕ) :
    magCount x k = ∑ j : Fin d, if (x j).natAbs = k then 1 else 0 := by
  rw [magCount, Fintype.card_subtype, Finset.card_filter]

/-- Match the two rows independently on each fiber, then assemble the matches
into a single coordinate permutation. No bound on the magnitudes is needed. -/
theorem congruent_of_magCount_eq {d : ℕ} {x y : Fin d → ℤ}
    (h : ∀ k, magCount x k = magCount y k) : OMA.S_oeis_a385525.Congruent x y := by
  let f (j : Fin d) := (x j).natAbs
  let g (j : Fin d) := (y j).natAbs
  let t (k : ℕ) : {j // f j = k} ≃ {j // g j = k} := Fintype.equivOfCardEq (h k)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight t).trans (Equiv.sigmaFiberEquiv g)), fun j => ?_⟩
  exact ((t (f j) ⟨j, rfl⟩).property).symm

private theorem one_to_five {n : ℕ} (h : 1 ≤ n ∧ n ≤ 5) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega

/-- Sum any natural-valued statistic on rows supported on magnitudes 1 to 5. -/
theorem sum_by_five {d : ℕ} (x : Fin d → ℤ)
    (hx : ∀ j, 1 ≤ (x j).natAbs ∧ (x j).natAbs ≤ 5) (f : ℕ → ℕ) :
    (∑ j, f (x j).natAbs) = f 1 * magCount x 1 + f 2 * magCount x 2 +
      f 3 * magCount x 3 + f 4 * magCount x 4 + f 5 * magCount x 5 := by
  simp only [magCount_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases one_to_five (hx j) with h | h | h | h | h <;> simp [h]

/-- In a fixed dimension the count of ones is determined by the other counts. -/
theorem congruent_of_counts_2_to_5 {d : ℕ} {x y : Fin d → ℤ}
    (hx : ∀ j, 1 ≤ (x j).natAbs ∧ (x j).natAbs ≤ 5)
    (hy : ∀ j, 1 ≤ (y j).natAbs ∧ (y j).natAbs ≤ 5)
    (h2 : magCount x 2 = magCount y 2) (h3 : magCount x 3 = magCount y 3)
    (h4 : magCount x 4 = magCount y 4) (h5 : magCount x 5 = magCount y 5) :
    OMA.S_oeis_a385525.Congruent x y := by
  have cx := sum_by_five x hx (fun _ => 1)
  have cy := sum_by_five y hy (fun _ => 1)
  simp only [one_mul] at cx cy
  have h1 : magCount x 1 = magCount y 1 := by omega
  apply congruent_of_magCount_eq
  intro k
  by_cases hk : 1 ≤ k ∧ k ≤ 5
  · rcases one_to_five hk with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have ax (j : Fin d) : (x j).natAbs ≠ k := fun he => hk (he ▸ hx j)
    have ay (j : Fin d) : (y j).natAbs ≠ k := fun he => hk (he ▸ hy j)
    simp [magCount_eq_sum, ax, ay]

/-- Each nonzero coordinate consumes one unit of squared length before the excess. -/
theorem row_excess {d b : ℕ} (x : Fin d → ℤ) (hn : ∀ j, x j ≠ 0)
    (hs : (∑ j, (x j)^2) = (b : ℤ)^2) :
    (∑ j, ((x j).natAbs ^ 2 - 1)) = b^2 - d := by
  have hc : ((↑(∑ j, (x j).natAbs ^ 2) : ℤ)) = (↑(b^2) : ℤ) := by
    simpa only [Nat.cast_sum, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hs
  have hs' : (∑ j, (x j).natAbs ^ 2) = b^2 := by exact_mod_cast hc
  have total : d + (∑ j, ((x j).natAbs ^ 2 - 1)) = b^2 := calc
    _ = ∑ j : Fin d, (1 + ((x j).natAbs ^ 2 - 1)) := by simp [Finset.sum_add_distrib]
    _ = ∑ j : Fin d, (x j).natAbs ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      have hj := pow_pos (Int.natAbs_pos.mpr (hn j)) 2
      omega
    _ = _ := hs'
  omega

/-- Even one magnitude at least six would contribute at least 35 excess. -/
theorem row_mag_bounds {d b : ℕ} (x : Fin d → ℤ) (hn : ∀ j, x j ≠ 0)
    (hs : (∑ j, (x j)^2) = (b : ℤ)^2) (he : b^2 - d < 30) :
    ∀ j, 1 ≤ (x j).natAbs ∧ (x j).natAbs ≤ 5 := by
  intro j
  refine ⟨Int.natAbs_pos.mpr (hn j), ?_⟩
  have hle : (x j).natAbs ^ 2 - 1 ≤ ∑ k : Fin d, ((x k).natAbs ^ 2 - 1) :=
    Finset.single_le_sum (fun k _ => Nat.zero_le ((x k).natAbs ^ 2 - 1)) (Finset.mem_univ j)
  rw [row_excess x hn hs] at hle
  by_contra! hbig
  have hsq : 6^2 ≤ (x j).natAbs ^ 2 := Nat.pow_le_pow_left hbig 2
  omega

/-- The excess equation determines the count of twos from the last three counts. -/
private abbrev TailProfile := Fin 4 × Fin 2 × Fin 2

private def tailWeight (p : TailProfile) : ℕ := 8 * p.1.val + 15 * p.2.1.val + 24 * p.2.2.val

private def tailsAt (e : ℕ) : Finset TailProfile :=
  Finset.univ.filter fun p => tailWeight p ≤ e ∧ tailWeight p % 3 = e % 3

-- Only 16 tails at each of 30 possible excesses. This is kernel `decide`.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem tailsAt_card : ∀ e : Fin 30, (tailsAt e.val).card ≤ 4 := by decide

theorem shape_bound {d m b : ℕ} (h : HasWalk d m b) (hm : 5 ≤ m) : d + 30 ≤ b^2 := by
  rcases h with ⟨_, _, edges, hr, _, hsep⟩
  by_contra! hsmall
  let e := b^2 - d
  have he : e < 30 := by dsimp [e]; omega
  have hb (i : Fin m) := row_mag_bounds (edges i) (hr i).1 (hr i).2.2 he
  have energy (i : Fin m) :
      3 * magCount (edges i) 2 + 8 * magCount (edges i) 3 +
        15 * magCount (edges i) 4 + 24 * magCount (edges i) 5 = e := by
    have hs := sum_by_five (edges i) (hb i) (fun n => n^2 - 1)
    rw [row_excess (edges i) (hr i).1 (hr i).2.2] at hs
    simpa [e] using hs.symm
  let tail (i : Fin m) : TailProfile :=
    (⟨magCount (edges i) 3, by have hi := energy i; omega⟩,
     ⟨magCount (edges i) 4, by have hi := energy i; omega⟩,
     ⟨magCount (edges i) 5, by have hi := energy i; omega⟩)
  have mem (i : Fin m) : tail i ∈ tailsAt e := by
    have hw : tailWeight (tail i) + 3 * magCount (edges i) 2 = e := by
      dsimp [tailWeight, tail]
      have hi := energy i
      omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · omega
    · simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n : ℕ => n % 3) hw
  let code (i : Fin m) : ↥(tailsAt e) := ⟨tail i, mem i⟩
  have hc : Fintype.card ↥(tailsAt e) < Fintype.card (Fin m) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact lt_of_le_of_lt (tailsAt_card ⟨e, he⟩) (by omega)
  obtain ⟨i, j, hij, hp⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  have h3 : magCount (edges i) 3 = magCount (edges j) 3 :=
    congrArg (fun p : ↥(tailsAt e) => p.val.1.val) hp
  have h4 : magCount (edges i) 4 = magCount (edges j) 4 :=
    congrArg (fun p : ↥(tailsAt e) => p.val.2.1.val) hp
  have h5 : magCount (edges i) 5 = magCount (edges j) 5 :=
    congrArg (fun p : ↥(tailsAt e) => p.val.2.2.val) hp
  have h2 : magCount (edges i) 2 = magCount (edges j) 2 := by
    have hi := energy i
    have hj := energy j
    omega
  exact hsep i j hij (congruent_of_counts_2_to_5 (hb i) (hb j) h2 h3 h4 h5)

end WalkProof

namespace WalkProof

open OMA.S_oeis_a385525
open scoped BigOperators

private structure Frame (d : ℕ) where
  edge : Fin 4 → Fin d → ℤ
  nz : ∀ i j, edge i j ≠ 0
  prim : ∀ i, Finset.univ.gcd (fun j => (edge i j).natAbs) = 1
  closed : ∀ j, (∑ i : Fin 4, edge i j) = 0

-- Stored by row: each column gives the four displacements along one axis.
private def seed : Frame 7 where
  edge := ![![5, 4, 2, 1, 1, 1, 1],
            ![1, 2, 4, -1, 3, 3, 3],
            ![-1, -4, -4, 2, -2, -2, -2],
            ![-5, -2, -2, -2, -2, -2, -2]]
  nz := by decide
  prim := by decide
  closed := by decide

private def q {d : ℕ} (u : Fin d → ℤ) : ℤ := ∑ j, (u j)^2
private def fourth {d : ℕ} (u : Fin d → ℤ) : ℕ := ∑ j, (u j).natAbs^4

private theorem seed_q : ∀ i : Fin 4, q (seed.edge i) = 49 := by decide

private def fingerprints : Fin 4 → ℕ := ![901, 517, 577, 721]

private theorem seed_fourth : ∀ i : Fin 4, fourth (seed.edge i) = fingerprints i := by decide
private theorem distinguish : ∀ i j : Fin 4, fingerprints i = fingerprints j → i = j := by decide

private theorem fourth_congr {d : ℕ} {u v : Fin d → ℤ} (h : OMA.S_oeis_a385525.Congruent u v) :
    fourth u = fourth v := by
  obtain ⟨s, hs⟩ := h
  exact Fintype.sum_equiv s (fun j => (u j).natAbs^4) (fun j => (v j).natAbs^4)
    (fun j => congrArg (fun x : ℕ => x^4) (hs j))

private def column (t : ℤ) (i : Fin 4) : ℤ := if i.val < 2 then t else -t

private theorem column_nz {t : ℤ} (ht : t ≠ 0) (i : Fin 4) : column t i ≠ 0 := by
  unfold column
  split <;> simpa using ht

private theorem column_closed (t : ℤ) : (∑ i : Fin 4, column t i) = 0 := by
  rw [Fin.sum_univ_four]
  change t + t + (-t) + (-t) = 0
  ring

private theorem column_sq (t : ℤ) (i : Fin 4) : (column t i)^2 = t^2 := by
  unfold column
  split <;> ring

private theorem column_abs (t : ℤ) (i : Fin 4) : (column t i).natAbs = t.natAbs := by
  unfold column
  split <;> simp

-- Appending any number of copies of (t,t,-t,-t) preserves primitivity:
-- the enlarged gcd divides every old entry, hence divides the old gcd, 1.
private def pad {d : ℕ} (f : Frame d) (n : ℕ) (t : ℤ) (ht : t ≠ 0) : Frame (d + n) where
  edge i := Fin.append (f.edge i) (fun _ : Fin n => column t i)
  nz i := Fin.addCases
    (fun j => by simpa only [Fin.append_left] using f.nz i j)
    (fun _ => by simpa only [Fin.append_right] using column_nz ht i)
  prim i := by
    apply Nat.eq_one_of_dvd_one
    rw [← f.prim i]
    apply Finset.dvd_gcd
    intro j _
    simpa only [Fin.append_left] using
      (Finset.gcd_dvd (f := fun k =>
        (Fin.append (f.edge i) (fun _ : Fin n => column t i) k).natAbs)
        (Finset.mem_univ (Fin.castAdd n j)))
  closed := Fin.addCases
    (fun j => by simpa only [Fin.append_left] using f.closed j)
    (fun _ => by simpa only [Fin.append_right] using column_closed t)

private theorem pad_q {d : ℕ} (f : Frame d) (n : ℕ) (t : ℤ) (ht : t ≠ 0) (i : Fin 4) :
    q ((pad f n t ht).edge i) = q (f.edge i) + (n : ℤ) * t^2 := by
  unfold q
  rw [Fin.sum_univ_add]
  simp [pad, column_sq]

private theorem pad_fourth {d : ℕ} (f : Frame d) (n : ℕ) (t : ℤ) (ht : t ≠ 0) (i : Fin 4) :
    fourth ((pad f n t ht).edge i) = fourth (f.edge i) + n * t.natAbs^4 := by
  unfold fourth
  rw [Fin.sum_univ_add]
  simp [pad, column_abs]

theorem pad_walk (a c r K : ℕ) (hK : K^2 = 49 + 4*a + 9*c + r) :
    HasWalk (7+a+c+r) 4 K := by
  have hpos : 0 < K := by
    cases K with
    | zero => norm_num at hK <;> omega
    | succ k => exact Nat.succ_pos k
  have hKz : (K : ℤ)^2 = 49 + 4*(a : ℤ) + 9*(c : ℤ) + (r : ℤ) := by
    exact_mod_cast hK
  let f := pad (pad (pad seed a 2 (by decide)) c 3 (by decide)) r 1 (by decide)
  refine ⟨by decide, hpos, f.edge, ?_, f.closed, ?_⟩
  · intro i
    refine ⟨f.nz i, f.prim i, ?_⟩
    change q (f.edge i) = (K : ℤ)^2
    simp only [f, pad_q, seed_q, hKz] <;> ring
  · intro i j hij hc
    apply hij
    apply distinguish i j
    have he := fourth_congr hc
    simp only [f, pad_fourth, seed_fourth] at he
    exact Nat.add_right_cancel (Nat.add_right_cancel (Nat.add_right_cancel he))

end WalkProof

namespace WalkProof

open OMA.S_oeis_a385525
open scoped BigOperators

/-- Side of a particular four-step walk; only dimensions 3 through 19 are used. -/
def smallK (d : ℕ) : ℕ :=
  match d with
  | 3 => 21
  | 4 => 13
  | 5 => 8
  | 6 => 9
  | 7 => 7
  | 8 => 7
  | 9 => 8
  | 10 => 7
  | _ => 8


-- The fourth moment is invariant under signed coordinate permutations. Testing
-- only its four values avoids enumerating any of the d! permutations.
private def smallMoment {d : ℕ} (r : Fin d → ℤ) : ℕ := ∑ j, (r j).natAbs ^ 4

private theorem smallOfEdges {d k : ℕ} (E : Fin 4 → Fin d → ℤ) (hk : 0 < k)
    (hrow : ∀ i, (∀ j, E i j ≠ 0) ∧ Finset.univ.gcd (fun j => (E i j).natAbs) = 1 ∧
      (∑ j, (E i j) ^ 2) = (k : ℤ) ^ 2)
    (hclosed : ∀ j, (∑ i : Fin 4, E i j) = 0)
    (hsep : ∀ i j : Fin 4, i ≠ j → smallMoment (E i) ≠ smallMoment (E j)) :
    HasWalk d 4 k := by
  refine ⟨by decide, hk, E, hrow, hclosed, ?_⟩
  intro i j hij hcon
  obtain ⟨s, hs⟩ := hcon
  apply hsep i j hij
  exact Fintype.sum_equiv s (fun t => (E i t).natAbs ^ 4) (fun t => (E j t).natAbs ^ 4)
    (fun t => congrArg (fun v : ℕ => v ^ 4) (hs t))


-- Side 21; row gcds (1,1,1,1); fourth moments (160881, 134673, 94353, 84273).
private def smallEdges3 : Fin 4 → Fin 3 → ℤ :=
  ![![20, 5, 4],
    ![-8, 19, -4],
    ![-4, -13, 16],
    ![-8, -11, -16]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW3 : HasWalk 3 4 (smallK 3) :=
  smallOfEdges smallEdges3 (by decide) (by decide) (by decide) (by decide)

-- Side 13; row gcds (1,1,1,1); fourth moments (14113, 12673, 15409, 9073).
private def smallEdges4 : Fin 4 → Fin 4 → ℤ :=
  ![![10, 8, 2, 1],
    ![2, 4, -10, -7],
    ![-4, -4, 4, 11],
    ![-8, -8, 4, -5]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW4 : HasWalk 4 4 (smallK 4) :=
  smallOfEdges smallEdges4 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (1924, 2500, 1348, 1540).
private def smallEdges5 : Fin 4 → Fin 5 → ℤ :=
  ![![6, 5, 1, 1, 1],
    ![1, -1, -2, -3, 7],
    ![-1, -3, -2, 5, -5],
    ![-6, -1, 3, -3, -3]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW5 : HasWalk 5 4 (smallK 5) :=
  smallOfEdges smallEdges5 (by decide) (by decide) (by decide) (by decide)

-- Side 9; row gcds (1,1,1,1); fourth moments (3045, 1893, 2085, 2661).
private def smallEdges6 : Fin 4 → Fin 6 → ℤ :=
  ![![7, 5, 2, 1, 1, 1],
    ![1, -1, -2, 5, 5, -5],
    ![-1, -1, 3, -3, -5, 6],
    ![-7, -3, -3, -3, -1, -2]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW6 : HasWalk 6 4 (smallK 6) :=
  smallOfEdges smallEdges6 (by decide) (by decide) (by decide) (by decide)

-- Side 7; row gcds (1,1,1,1); fourth moments (901, 517, 577, 721).
private def smallEdges7 : Fin 4 → Fin 7 → ℤ :=
  ![![5, 4, 2, 1, 1, 1, 1],
    ![1, 2, 4, -1, 3, 3, 3],
    ![-1, -4, -4, 2, -2, -2, -2],
    ![-5, -2, -2, -2, -2, -2, -2]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW7 : HasWalk 7 4 (smallK 7) :=
  smallOfEdges smallEdges7 (by decide) (by decide) (by decide) (by decide)

-- Side 7; row gcds (1,1,1,1); fourth moments (1333, 613, 757, 373).
private def smallEdges8 : Fin 4 → Fin 8 → ℤ :=
  ![![6, 2, 2, 1, 1, 1, 1, 1],
    ![-1, 1, 1, 1, -2, -3, 4, 4],
    ![-2, -1, -1, -1, -2, 5, -2, -3],
    ![-3, -2, -2, -1, 3, -3, -3, -2]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW8 : HasWalk 8 4 (smallK 8) :=
  smallOfEdges smallEdges8 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (1048, 1444, 664, 724).
private def smallEdges9 : Fin 4 → Fin 9 → ℤ :=
  ![![5, 4, 3, 3, 1, 1, 1, 1, 1],
    ![-1, -1, -1, 2, -2, -2, -2, 3, 6],
    ![-1, -1, -1, -3, 3, -3, -3, -3, -4],
    ![-3, -2, -1, -2, -2, 4, 4, -1, -3]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW9 : HasWalk 9 4 (smallK 9) :=
  smallOfEdges smallEdges9 (by decide) (by decide) (by decide) (by decide)

-- Side 7; row gcds (1,1,1,1); fourth moments (889, 505, 565, 709).
private def smallEdges10 : Fin 4 → Fin 10 → ℤ :=
  ![![5, 4, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, 1, 1, -1, 3, 3, -3, 4],
    ![-1, -1, -1, -1, -1, 2, -2, -2, 4, -4],
    ![-5, -2, -1, -1, -1, -2, -2, -2, -2, -1]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW10 : HasWalk 10 4 (smallK 10) :=
  smallOfEdges smallEdges10 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (1000, 616, 676, 820).
private def smallEdges11 : Fin 4 → Fin 11 → ℤ :=
  ![![5, 4, 2, 1, 1, 1, 1, 1, 1, 2, 3],
    ![1, 2, 4, -1, 3, 3, 3, 1, 1, 2, 3],
    ![-1, -4, -4, 2, -2, -2, -2, -1, -1, -2, -3],
    ![-5, -2, -2, -2, -2, -2, -2, -1, -1, -2, -3]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW11 : HasWalk 11 4 (smallK 11) :=
  smallOfEdges smallEdges11 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (1432, 712, 856, 472).
private def smallEdges12 : Fin 4 → Fin 12 → ℤ :=
  ![![6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 3],
    ![-1, 1, 1, 1, -2, -3, 4, 4, 1, 1, 2, 3],
    ![-2, -1, -1, -1, -2, 5, -2, -3, -1, -1, -2, -3],
    ![-3, -2, -2, -1, 3, -3, -3, -2, -1, -1, -2, -3]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW12 : HasWalk 12 4 (smallK 12) :=
  smallOfEdges smallEdges12 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (952, 568, 628, 772).
private def smallEdges13 : Fin 4 → Fin 13 → ℤ :=
  ![![5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2],
    ![1, 2, 4, -1, 3, 3, 3, 1, 1, 1, 2, 2, 2],
    ![-1, -4, -4, 2, -2, -2, -2, -1, -1, -1, -2, -2, -2],
    ![-5, -2, -2, -2, -2, -2, -2, -1, -1, -1, -2, -2, -2]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW13 : HasWalk 13 4 (smallK 13) :=
  smallOfEdges smallEdges13 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (988, 604, 664, 808).
private def smallEdges14 : Fin 4 → Fin 14 → ℤ :=
  ![![5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3],
    ![1, 2, 4, -1, 3, 3, 3, 1, 1, 1, 1, 1, 1, 3],
    ![-1, -4, -4, 2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -3],
    ![-5, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -3]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW14 : HasWalk 14 4 (smallK 14) :=
  smallOfEdges smallEdges14 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (1420, 700, 844, 460).
private def smallEdges15 : Fin 4 → Fin 15 → ℤ :=
  ![![6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3],
    ![-1, 1, 1, 1, -2, -3, 4, 4, 1, 1, 1, 1, 1, 1, 3],
    ![-2, -1, -1, -1, -2, 5, -2, -3, -1, -1, -1, -1, -1, -1, -3],
    ![-3, -2, -2, -1, 3, -3, -3, -2, -1, -1, -1, -1, -1, -1, -3]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW15 : HasWalk 15 4 (smallK 15) :=
  smallOfEdges smallEdges15 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (940, 556, 616, 760).
private def smallEdges16 : Fin 4 → Fin 16 → ℤ :=
  ![![5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2],
    ![1, 2, 4, -1, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 2, 2],
    ![-1, -4, -4, 2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -2, -2],
    ![-5, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -2, -2]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW16 : HasWalk 16 4 (smallK 16) :=
  smallOfEdges smallEdges16 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (1372, 652, 796, 412).
private def smallEdges17 : Fin 4 → Fin 17 → ℤ :=
  ![![6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2],
    ![-1, 1, 1, 1, -2, -3, 4, 4, 1, 1, 1, 1, 1, 1, 1, 2, 2],
    ![-2, -1, -1, -1, -2, 5, -2, -3, -1, -1, -1, -1, -1, -1, -1, -2, -2],
    ![-3, -2, -2, -1, 3, -3, -3, -2, -1, -1, -1, -1, -1, -1, -1, -2, -2]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW17 : HasWalk 17 4 (smallK 17) :=
  smallOfEdges smallEdges17 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (1408, 688, 832, 448).
private def smallEdges18 : Fin 4 → Fin 18 → ℤ :=
  ![![6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 3, -3, 4, 4],
    ![-2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 3, -1, 5, -2, -3],
    ![-3, -1, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -3, -3, -3, -3, -2]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW18 : HasWalk 18 4 (smallK 18) :=
  smallOfEdges smallEdges18 (by decide) (by decide) (by decide) (by decide)

-- Side 8; row gcds (1,1,1,1); fourth moments (928, 544, 604, 748).
private def smallEdges19 : Fin 4 → Fin 19 → ℤ :=
  ![![5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2],
    ![1, 2, 4, -1, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2],
    ![-1, -4, -4, 2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -2],
    ![-5, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -2]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem smallW19 : HasWalk 19 4 (smallK 19) :=
  smallOfEdges smallEdges19 (by decide) (by decide) (by decide) (by decide)

/-- Explicit pairwise noncongruent primitive four-step walks in the finite range. -/
theorem small_walk (d : ℕ) (hd : 3 ≤ d) (hu : d < 20) : HasWalk d 4 (smallK d) := by
  interval_cases d
  · exact smallW3
  · exact smallW4
  · exact smallW5
  · exact smallW6
  · exact smallW7
  · exact smallW8
  · exact smallW9
  · exact smallW10
  · exact smallW11
  · exact smallW12
  · exact smallW13
  · exact smallW14
  · exact smallW15
  · exact smallW16
  · exact smallW17
  · exact smallW18
  · exact smallW19

end WalkProof

namespace WalkProof

open OMA.S_oeis_a385525
open scoped BigOperators

/-- Nondecreasing lists of `n` entries at least `lo` with square sum `s`.
If the first entry is `a`, all `n` entries cost at least `a²` each. -/
private def squareParts : (n lo s : ℕ) → List (List ℕ)
  | 0, _, s => if s = 0 then [[]] else []
  | n+1, lo, s =>
    (List.range' lo ((s / (n+1)).sqrt + 1 - lo)).flatMap fun a =>
      (squareParts n a (s - a^2)).map (a :: ·)

private def sqSum (l : List ℕ) := (l.map (fun a => a^2)).sum

private theorem sqSum_lower (a : ℕ) (l : List ℕ) (h : ∀ x ∈ l, a ≤ x) :
    a^2 * l.length ≤ sqSum l := by
  induction l with
  | nil => simp [sqSum]
  | cons x xs ih =>
    have hx := Nat.pow_le_pow_left (h x (.head _)) 2
    have ht := ih (fun y hy => h y (.tail _ hy))
    simp only [List.length_cons, Nat.mul_succ, sqSum, List.map_cons, List.sum_cons]
    rw [Nat.add_comm (a^2 * xs.length) (a^2)]
    exact Nat.add_le_add hx ht

private theorem mem_squareParts (l : List ℕ) (lo : ℕ)
    (hs : l.Pairwise (· ≤ ·)) (hl : ∀ x ∈ l, lo ≤ x) :
    l ∈ squareParts l.length lo (sqSum l) := by
  induction l generalizing lo with
  | nil => simp [sqSum, squareParts]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    have hlow := hl a (.head _)
    have hcost : a^2 * (xs.length+1) ≤ sqSum (a :: xs) := by
      simpa [Nat.mul_succ, sqSum, Nat.add_comm] using Nat.add_le_add_left (sqSum_lower a xs ha) (a^2)
    have hhigh : a ≤ ((sqSum (a :: xs)) / (xs.length+1)).sqrt :=
      Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 hcost)
    simp only [List.length_cons, squareParts, List.mem_flatMap, List.mem_map]
    refine ⟨a, List.mem_range'.2 ⟨a - lo, by omega, by simp; omega⟩, xs, ?_, rfl⟩
    simpa [sqSum] using ih a ht ha

/-- It suffices to impose the 2-part of primitivity. This matters at `(d,b) = (4,10)`. -/
private def edgeParts (d b : ℕ) : List (List ℕ) :=
  (squareParts d 1 (b^2)).filter fun l => l.any fun a => decide (¬ 2 ∣ a)

private def sortedMags {d : ℕ} (x : Fin d → ℤ) : List ℕ :=
  let f := fun i => (x i).natAbs
  List.ofFn (f ∘ Tuple.sort f)

private theorem sortedMags_mem {d b : ℕ} (x : Fin d → ℤ)
    (hn : ∀ i, x i ≠ 0) (hg : Finset.univ.gcd (fun i => (x i).natAbs) = 1)
    (hq : (∑ i, (x i)^2) = (b : ℤ)^2) : sortedMags x ∈ edgeParts d b := by
  let f := fun i => (x i).natAbs
  let σ := Tuple.sort f
  let l := List.ofFn (f ∘ σ)
  have hsorted : l.Pairwise (· ≤ ·) := by
    apply List.pairwise_ofFn.2
    intro i j hij
    exact Tuple.monotone_sort f hij.le
  have hpos : ∀ a ∈ l, 1 ≤ a := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact Int.natAbs_pos.2 (hn (σ i))
  have hZ : (∑ i, ((f i : ℕ) : ℤ)^2) = (b : ℤ)^2 := by
    simpa only [f, Int.natCast_natAbs, sq_abs] using hq
  have hN : (∑ i, (f i)^2) = b^2 := by exact_mod_cast hZ
  have hsum : sqSum l = b^2 := by
    rw [sqSum, List.map_ofFn, Fin.sum_ofFn]
    exact (Equiv.sum_comp σ (fun i => (f i)^2)).trans hN
  have hlen : l.length = d := List.length_ofFn
  have hmem := mem_squareParts l 1 hsorted hpos
  rw [hsum, hlen] at hmem
  change l ∈ (squareParts d 1 (b^2)).filter _
  apply List.mem_filter.2
  refine ⟨hmem, List.any_eq_true.2 ?_⟩
  have hex : ∃ j, ¬ 2 ∣ f j := by
    by_contra! hall
    have he : 2 ∣ Finset.univ.gcd f := Finset.dvd_gcd fun j _ => hall j
    rw [show Finset.univ.gcd f = 1 from hg] at he
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨f j, List.mem_ofFn.2 ⟨σ.symm j, ?_⟩, decide_eq_true hj⟩
  simp

private theorem congruent_of_sortedMags_eq {d : ℕ} {x y : Fin d → ℤ}
    (h : sortedMags x = sortedMags y) : OMA.S_oeis_a385525.Congruent x y := by
  let f := fun i => (x i).natAbs
  let g := fun i => (y i).natAbs
  have he : f ∘ Tuple.sort f = g ∘ Tuple.sort g := List.ofFn_injective h
  refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), fun j => ?_⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply, f, g] using
    congrFun he ((Tuple.sort f).symm j)

private theorem edgeParts_bound {d m b : ℕ} (hw : HasWalk d m b) :
    m ≤ (edgeParts d b).length := by
  classical
  obtain ⟨_, _, e, he, _, hdist⟩ := hw
  let L := edgeParts d b
  have mem (i : Fin m) : sortedMags (e i) ∈ L :=
    sortedMags_mem (e i) (he i).1 (he i).2.1 (he i).2.2
  let F (i : Fin m) : ↥L.toFinset := ⟨_, List.mem_toFinset.2 (mem i)⟩
  have hinj : Function.Injective F := by
    intro i j hij
    by_contra hn
    exact hdist i j hn (congruent_of_sortedMags_eq (congrArg Subtype.val hij))
  have hcard : m ≤ L.toFinset.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective F hinj
  exact hcard.trans L.toFinset_card_le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem finite_part_check (d : ℕ) (hd : 3 ≤ d) (hu : d < 20) :
    smallK d ≤ 21 ∧ ∀ b : Fin 17, 5 * (b : ℕ) < 4 * smallK d →
      (edgeParts d b).length < 5 := by
  interval_cases d <;> decide +kernel

theorem small_bound (d : ℕ) (hd : 3 ≤ d) (hu : d < 20) {m b : ℕ}
    (hw : HasWalk d m b) (hm : 5 ≤ m) : 4 * smallK d ≤ m*b := by
  by_contra! hbad
  obtain ⟨hk, hcheck⟩ := finite_part_check d hd hu
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_right b hm) hbad
  have hb : b < 17 := by omega
  have h := hcheck ⟨b, hb⟩ hsmall
  exact (not_lt_of_ge (hm.trans (edgeParts_bound hw))) h

end WalkProof

namespace WalkProof

open OMA.S_oeis_a385525

/-- Every sufficiently large excess can be spent on coordinates of magnitude
2 and 3, using at most seven coordinates of magnitude 2. -/
private theorem coins (D : ℕ) (h : 24 ≤ D) : ∃ a c : ℕ, a ≤ 7 ∧ D = 3*a + 8*c := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases h32 : 32 ≤ D
    · obtain ⟨a, c, ha, hc⟩ := ih (D-8) (by omega) (by omega)
      exact ⟨a, c+1, ha, by omega⟩
    · have h31 : D ≤ 31 := by omega
      interval_cases D <;> first
        | exact ⟨0, 3, by decide⟩ | exact ⟨3, 2, by decide⟩
        | exact ⟨6, 1, by decide⟩ | exact ⟨1, 3, by decide⟩
        | exact ⟨4, 2, by decide⟩ | exact ⟨7, 1, by decide⟩
        | exact ⟨2, 3, by decide⟩ | exact ⟨5, 2, by decide⟩

private theorem large_walk (d : ℕ) (hd : 20 ≤ d) :
    ∃ K, HasWalk d 4 K ∧ ∀ m b, HasWalk d m b → 5 ≤ m → 4*K ≤ m*b := by
  have ex : ∃ b : ℕ, d+30 ≤ b^2 := ⟨d+30, by nlinarith⟩
  let B := Nat.find ex
  have hlo : d+30 ≤ B^2 := Nat.find_spec ex
  have eight : 8 ≤ B := by
    by_contra! h
    have hs : B^2 ≤ 7^2 := Nat.pow_le_pow_left (by omega : B ≤ 7) 2
    omega
  have hprev : ¬ d+30 ≤ (B-1)^2 := Nat.find_min ex (show B-1 < B by omega)
  have hb : (B-1)+1 = B := by omega
  have hup : B^2 ≤ d+2*B+28 := by nlinarith [hprev, congrArg (fun x : ℕ => x^2) hb]
  have bd : B+9 ≤ d := by
    have hs : d+30 ≤ (d-9)^2 := by
      have hh : d-9+9 = d := by omega
      have hh' : 11 ≤ d-9 := by omega
      nlinarith [Nat.mul_le_mul_right (d-9) hh']
    have hm : B ≤ d-9 := Nat.find_min' ex hs
    omega
  let D := (B+2)^2 - (d+42)
  have identity : (B+2)^2 = D+d+42 := by
    dsimp [D]
    have hlarge : d+42 ≤ (B+2)^2 := by nlinarith
    omega
  have hD : 24 ≤ D := by nlinarith
  obtain ⟨a,c,ha,hc⟩ := coins D hD
  have space : 7+a+c ≤ d := by
    have upper : D+10 ≤ 6*B := by nlinarith
    omega
  let r := d-(7+a+c)
  have dim : 7+a+c+r = d := by dsimp [r]; omega
  have len : (B+2)^2 = 49+4*a+9*c+r := by omega
  refine ⟨B+2, dim ▸ pad_walk a c r (B+2) len, ?_⟩
  intro m b hw hm
  have hb' : B ≤ b := Nat.find_min' ex (shape_bound hw hm)
  exact le_trans (by omega : 4*(B+2) ≤ 5*B) (Nat.mul_le_mul hm hb')

private theorem three_le {d m b : ℕ} (hd : 3 ≤ d) (h : HasWalk d m b) : 3 ≤ m := by
  obtain ⟨hm, _, v, hv, closed, sep⟩ := h
  by_contra! hsmall
  have cases' : m = 1 ∨ m = 2 := by omega
  rcases cases' with rfl | rfl
  · let j : Fin d := ⟨0, by omega⟩
    exact (hv 0).1 j (by simpa using closed j)
  · apply sep 0 1 (by decide)
    refine ⟨Equiv.refl _, fun j => ?_⟩
    have hj := closed j
    rw [Fin.sum_univ_two] at hj
    have he : v 0 j = -(v 1 j) := by omega
    simp [he]

end WalkProof

open OMA.S_oeis_a385525 WalkProof in
theorem OMA.solution : type_of% @OMA.S_oeis_a385525.main := by
  classical
  intro d hd
  have bound : ∃ K, HasWalk d 4 K ∧ ∀ m b, HasWalk d m b → 5 ≤ m → 4*K ≤ m*b := by
    by_cases h : d < 20
    · exact ⟨smallK d, small_walk d hd h, fun _ _ hw hm => small_bound d hd h hw hm⟩
    · exact large_walk d (by omega)
  obtain ⟨K, w, lower⟩ := bound
  let Good (L : ℕ) := ∃ m b : ℕ, (m = 3 ∨ m = 4) ∧ HasWalk d m b ∧ L = m*b
  have ex : ∃ L, Good L := ⟨4*K, 4, K, Or.inr rfl, w, rfl⟩
  obtain ⟨m,b,hm,hw,he⟩ := Nat.find_spec ex
  refine ⟨m,b,hm,hw,⟨⟨m,b,hw,rfl⟩, ?_⟩⟩
  rintro L ⟨s,t,hst,rfl⟩
  rw [← he]
  by_cases h5 : 5 ≤ s
  · exact (Nat.find_min' ex (show Good (4*K) from ⟨4,K,Or.inr rfl,w,rfl⟩)).trans (lower s t hst h5)
  · have := three_le hd hst
    exact Nat.find_min' ex (show Good (s*t) from ⟨s,t,by omega,hst,rfl⟩)
