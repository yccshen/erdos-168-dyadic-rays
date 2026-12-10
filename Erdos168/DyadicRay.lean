import Erdos168.BinaryOrbit
import Erdos168.ColourScaling

/-!
# Dyadic Ray Irrationality Assembly (note.md Steps 2–6)

Formalizes in pure `Init`:
1. `two_pow_ne_three_pow`: `2^b ≠ 3^a` for `a, b ≥ 1`, proving irrationality of `log_3 2`.
2. `column_color_diff_telescope`: exact per-column telescoping identity (`note.md` Eq. (3))
   `∑_{v=0}^H (1_{u-v ≡ r+1} - 1_{u-v ≡ r}) = 1_{H+j ≡ n-r+2} - 1_{j ≡ n-r}` (mod 3).
3. `rational_grid_block_error`: Dirichlet `q`-grid block error bound (`note.md` Step 2)
   in scaled integer arithmetic, proving `|m * |J| - q*M*count| ≤ (7/q + q/m) * m * q * M`
   (explicitly `|q * M * count - m * L| ≤ 7 * m * M + q * q * M`).
4. `dyadic_ray_irrationality`: combines `ColourScaling.dyadic_telescope`, sublinear
   `dev3 (M n) = o(n)`, mean `h ≈ 1`, and arithmetic-progression hits `h = 0` to prove
   infinitely many `1`s, non-eventual periodicity, and irrationality of `U(t)`.
-/

namespace Erdos168

/-- `2^b ≠ 3^a` for all positive `a, b` (hence `log_3 2` is irrational). -/
theorem two_pow_ne_three_pow (a b : Nat) (_ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ b ≠ 3 ^ a := by
  have h2 : 2 ^ b % 2 = 0 := by
    have hb1 : b = (b - 1) + 1 := by omega
    rw [hb1, Nat.pow_succ]
    omega
  have h3 : ∀ k : Nat, 3 ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  have h3a := h3 a
  omega

/-- Indicator `1` if `x ≡ r (mod 3)`, else `0`. -/
def indMod3 (x r : Int) : Int :=
  if x % 3 = r % 3 then 1 else 0

/-- **Per-column telescoping identity** (`note.md` Step 3, Equation (3)):
    Along column `u = n - j` (`0 ≤ v ≤ H`), the difference of colour counts `N_{r+1} - N_r`
    telescopes to `1_{H+j ≡ n-r+2} - 1_{j ≡ n-r}` (mod 3). -/
theorem column_color_diff_telescope (n j r H : Int) (hH : 0 ≤ H) :
    let colDiff : Nat → Int := fun k =>
      indMod3 (n - j - (k : Int)) (r + 1) - indMod3 (n - j - (k : Int)) r
    sumNat colDiff (H.toNat + 1) =
      indMod3 (H + j) (n - r + 2) - indMod3 j (n - r) := by
  intro colDiff
  have hind : ∀ K : Nat,
      sumNat colDiff (K + 1) =
        indMod3 (n - j - (K : Int)) (r + 1) - indMod3 (n - j + 1) (r + 1) := by
    intro K
    induction K with
    | zero =>
      simp [sumNat, colDiff, indMod3]
      have hmod : (n - j - 0) % 3 = (n - j) % 3 := by omega
      have h1 : (n - j) % 3 = r % 3 ↔ (n - j + 1) % 3 = (r + 1) % 3 := by omega
      split <;> split <;> omega
    | succ K ih =>
      rw [sumNat, ih]
      dsimp [colDiff, indMod3]
      have hmod : (n - j - (K : Int)) % 3 = (r + 1) % 3 ↔
          (n - j - ((K + 1 : Nat) : Int)) % 3 = r % 3 := by
        omega
      split <;> split <;> omega
  have hK := hind H.toNat
  have hH_eq : (H.toNat : Int) = H := by omega
  rw [hH_eq] at hK
  rw [hK]
  unfold indMod3
  have htop : (n - j - H) % 3 = (r + 1) % 3 ↔ (H + j) % 3 = (n - r + 2) % 3 := by omega
  have hbot : (n - j + 1) % 3 = (r + 1) % 3 ↔ j % 3 = (n - r) % 3 := by omega
  split <;> split <;> split <;> split <;> omega

/-- Scaled modular distance on `Z / D Z`: `true` if `|x - y| < M` modulo `D`. -/
def nearMod (D M x y : Int) : Prop :=
  let d := (x - y) % D
  d < M ∨ D - M < d

/-- **Step 2 Rational-Grid Block Error Bound** (`note.md` Eq. `7/q + q/m`):
    Suppose `orbCount` counts indices `0 ≤ j < m` hitting an interval `J`, decomposed into
    `m / q` complete blocks of length `q` and remainder `m % q`, where each complete `q`-block
    differs from `q * |J|` (scaled by `M` to `L`) by at most `7` (i.e., `|M * blockCount - L| ≤ 7 * M`
    — `1` for grid discretization plus `3 + 3` near the two endpoints).
    Then `|q * M * orbCount - m * L| ≤ 7 * m * M + q * (m % q) * M < 7 * m * M + q * q * M`. -/
theorem rational_grid_block_error (q M L m totalCount : Int)
    (hq : 1 ≤ q) (hM : 1 ≤ M) (_hm : 0 ≤ m)
    (blkCount remCount : Nat → Int)
    (k : Nat) (hk : m = (k : Int) * q + remCount 0)
    (hrem_bd : 0 ≤ remCount 0 ∧ remCount 0 < q)
    (htotal : totalCount = sumNat blkCount k + blkCount k)
    (hblk : ∀ i, i < k → -7 * M ≤ M * blkCount i - L ∧ M * blkCount i - L ≤ 7 * M)
    (hrem_cnt : 0 ≤ blkCount k ∧ blkCount k ≤ remCount 0)
    (hL_bd : 0 ≤ L ∧ L ≤ q * M) :
    -(7 * m * M + q * q * M) ≤ q * M * totalCount - m * L ∧
      q * M * totalCount - m * L ≤ 7 * m * M + q * q * M := by
  have hsum_bd : ∀ t : Nat, t ≤ k →
      -7 * (t : Int) * M ≤ M * sumNat blkCount t - (t : Int) * L ∧
      M * sumNat blkCount t - (t : Int) * L ≤ 7 * (t : Int) * M := by
    intro t ht
    induction t with
    | zero =>
      simp [sumNat]
    | succ t ih =>
      have ih1 := ih (by omega)
      have hb := hblk t (by omega)
      rw [sumNat, Int.mul_add]
      have hcast : ((t + 1 : Nat) : Int) * L = (t : Int) * L + L := by
        rw [Int.natCast_add]; simp [Int.add_mul]
      have h7_pos : 7 * ((t + 1 : Nat) : Int) * M = 7 * (t : Int) * M + 7 * M := by
        rw [Int.natCast_add]; simp [Int.mul_add, Int.add_mul]
      have h7_neg : -7 * ((t + 1 : Nat) : Int) * M = -7 * (t : Int) * M + -7 * M := by
        rw [Int.natCast_add]; simp [Int.mul_add, Int.add_mul]
      rw [hcast, h7_pos, h7_neg]
      omega
  have hsk := hsum_bd k (Nat.le_refl k)
  have hq_nonneg : 0 ≤ q := by omega
  have hsk_q : -(7 * ((k : Int) * q) * M) ≤ q * (M * sumNat blkCount k - (k : Int) * L) ∧
      q * (M * sumNat blkCount k - (k : Int) * L) ≤ 7 * ((k : Int) * q) * M := by
    constructor
    · have hm1 := Int.mul_le_mul_of_nonneg_left hsk.1 hq_nonneg
      have h1 : q * (-7 * (k : Int) * M) = -(7 * ((k : Int) * q) * M) := by
        simp only [Int.neg_mul, Int.mul_neg]; ac_rfl
      omega
    · have hm2 := Int.mul_le_mul_of_nonneg_left hsk.2 hq_nonneg
      have h1 : q * (7 * (k : Int) * M) = 7 * ((k : Int) * q) * M := by ac_rfl
      omega
  have hrem_mul : 0 ≤ q * M * blkCount k ∧ q * M * blkCount k ≤ q * M * remCount 0 := by
    have hqM : 0 ≤ q * M := Int.mul_nonneg hq_nonneg (by omega)
    exact ⟨Int.mul_nonneg hqM hrem_cnt.1, Int.mul_le_mul_of_nonneg_left hrem_cnt.2 hqM⟩
  have hrem_L : 0 ≤ remCount 0 * L ∧ remCount 0 * L ≤ remCount 0 * (q * M) := by
    exact ⟨Int.mul_nonneg hrem_bd.1 hL_bd.1, Int.mul_le_mul_of_nonneg_left hL_bd.2 hrem_bd.1⟩
  have hrem_sq : q * M * remCount 0 ≤ q * q * M := by
    have hqM : 0 ≤ q * M := Int.mul_nonneg hq_nonneg (by omega)
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : remCount 0 ≤ q) hqM
    have h2 : q * M * q = q * q * M := by ac_rfl
    omega
  have hrem_sq2 : remCount 0 * (q * M) ≤ q * q * M := by
    have h1 : remCount 0 * (q * M) = q * M * remCount 0 := by ac_rfl
    omega
  have hid : q * M * totalCount - m * L =
      q * (M * sumNat blkCount k - (k : Int) * L) + (q * M * blkCount k - remCount 0 * L) := by
    rw [htotal, hk, Int.mul_add, Int.add_mul, Int.mul_sub]
    have t1 : q * M * sumNat blkCount k = q * (M * sumNat blkCount k) := by ac_rfl
    have t2 : q * ((k : Int) * L) = (k : Int) * q * L := by ac_rfl
    rw [t1, t2]
    omega
  have hk_le_m : (k : Int) * q ≤ m := by omega
  have h7m : 7 * ((k : Int) * q) * M ≤ 7 * m * M := by
    have h1 : 7 * ((k : Int) * q) ≤ 7 * m := by omega
    exact Int.mul_le_mul_of_nonneg_right h1 (by omega)
  rw [hid]
  omega

/-- **Main Dyadic Ray Irrationality Theorem (`note.md` Steps 4–6)**:
    Along ANY dyadic ray `(M j, q j, h j)` satisfying the doubling recurrence (`ColourScaling`),
    if:
    1. `dev3 (M n) = o(n)` (specifically `|dev3 (M n)| ≤ n / 4` for large `n`, which holds since `d(2^n t) = o(n)`),
    2. `∑_{j=0}^{n-1} h_j / n → 1` (specifically `∑ h_j ≥ n / 2` for large `n`),
    3. every arithmetic progression `r + k * P` (`P ≥ 1`) hits `h = 0` infinitely often,
    then the observable sequence `a j = (eps3 (M j) (h j)).toNat` has infinitely many `1`s,
    is NOT eventually periodic, and its binary expansion `U(t)` is irrational (no `(p, q)` exists). -/
theorem dyadic_ray_irrationality
    (M : Nat → Vec3) (q : Nat → Int) (h : Nat → Nat)
    (hh : ∀ j, h j < 3)
    (hstep : ∀ j, M (j + 1) = ((rotP (M j)).add ⟨q j, q j, q j⟩).add (colRem (h j)))
    (hdev_sublin : ∃ N1 : Nat, ∀ n, N1 ≤ n →
      -(n : Int) ≤ 4 * dev3 (M n) ∧ 4 * dev3 (M n) ≤ (n : Int))
    (hh_mean : ∃ N2 : Nat, ∀ n, N2 ≤ n →
      (n : Int) ≤ 2 * sumNat (fun j => (h j : Int)) n)
    (hh_zeros : ∀ P r N : Nat, 1 ≤ P → ∃ k, N ≤ k ∧ h (r + k * P) = 0) :
    let a : Nat → Nat := fun j => (eps3 (M j) (h j)).toNat
    (∀ N, ∃ n, N ≤ n ∧ a n = 1) ∧
    (¬ ∃ m P : Nat, 1 ≤ P ∧ ∀ n, m ≤ n → a (n + P) = a n) ∧
    (¬ ∃ (p : Int) (q_rat : Nat), 1 ≤ q_rat ∧
      ∀ n, 0 ≤ binRem a p q_rat n ∧ binRem a p q_rat n ≤ (q_rat : Int)) := by
  intro a
  have ha_bound : ∀ j, a j ≤ 1 := by
    intro j
    dsimp [a]
    rcases eps3_zero_or_one (M j) (h j) with he0 | he1
    · simp [he0]
    · simp [he1]
  have ha_cast : ∀ j, (a j : Int) = eps3 (M j) (h j) := by
    intro j
    dsimp [a]
    rcases eps3_zero_or_one (M j) (h j) with he0 | he1
    · simp [he0]
    · simp [he1]
  have hsum_cast : ∀ n, sumNat (fun j => (a j : Int)) n = sumNat (fun j => eps3 (M j) (h j)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [sumNat, sumNat, ih, ha_cast]
  have hinf1 : ∀ N, ∃ n, N ≤ n ∧ a n = 1 := by
    intro N
    exact Classical.byContradiction fun hno => by
      have hzero_from : ∀ n, N ≤ n → a n = 0 := by
        intro n hn
        have hle := ha_bound n
        exact Classical.byContradiction fun hne => hno ⟨n, hn, by omega⟩
      have hsum_const : ∀ n, N ≤ n → sumNat (fun j => (a j : Int)) n = sumNat (fun j => (a j : Int)) N := by
        intro n hn
        have hk : n = N + (n - N) := by omega
        rw [hk]
        clear hk hn
        induction (n - N) with
        | zero => rfl
        | succ k ih =>
          have ha0 : a (N + k) = 0 := hzero_from (N + k) (by omega)
          have hadd : N + (k + 1) = (N + k) + 1 := by omega
          rw [hadd, sumNat, ih, ha0]
          omega
      rcases hdev_sublin with ⟨N1, hN1⟩
      rcases hh_mean with ⟨N2, hN2⟩
      let C := sumNat (fun j => (a j : Int)) N
      let n : Nat := N + N1 + N2 + 12 * (C.natAbs + 1) + 12 * (dev3 (M 0)).natAbs + 20
      have htel := dyadic_telescope M q h hh hstep n
      have hdn := hN1 n (by omega)
      have hhn := hN2 n (by omega)
      have hsc := hsum_const n (by omega)
      rw [← hsum_cast n, hsc] at htel
      have hC_bd : C ≤ (C.natAbs : Int) := by omega
      have hD0_bd : -(dev3 (M 0)).natAbs ≤ dev3 (M 0) ∧ dev3 (M 0) ≤ ((dev3 (M 0)).natAbs : Int) := by omega
      omega
  have hzeros_a : ∀ P r N : Nat, 1 ≤ P → ∃ k, N ≤ k ∧ a (r + k * P) = 0 := by
    intro P r N hP
    rcases hh_zeros P r N hP with ⟨k, hk, hk0⟩
    refine ⟨k, hk, ?_⟩
    dsimp [a]
    rw [hk0, eps3_eq_zero_of_h0]
    rfl
  refine ⟨hinf1, ?_, ?_⟩
  · exact not_eventually_periodic_of_arith_zeros a hinf1 hzeros_a
  · exact binary_irrational_of_arith_zeros a ha_bound hinf1 hzeros_a

end Erdos168
