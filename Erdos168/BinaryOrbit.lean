import Erdos168.MarginalIrrationality

/-!
# Binary Orbit & Eventual Periodicity for Irrationality (Dyadic Rays Steps 5–6)

Formalizes in pure `Init`:
1. `pigeonhole_nat`: pure-`Init` finite pigeonhole principle on `Nat → Fin-bounded Nat`.
2. `binary_rational_eventually_periodic`: if a binary sequence `a : Nat → Nat` (`a n ≤ 1`)
   contains infinitely many `0`s and infinitely many `1`s, and `U = ∑ a(n) * 2^{-(n+1)}`
   has a rational approximation `(p, q)` with `0 ≤ p * 2^n - q * digitsVal 2 a n ≤ q` for all `n`,
   then `0 < rem n < q` strictly for all `n` (ruling out dual binary expansions) and `a` is eventually periodic.
3. `not_eventually_periodic_of_arith_zeros`: if `a` has infinitely many `1`s and hits `0`
   infinitely often along every arithmetic progression `r + k * P` (`P ≥ 1`), then `a` is not eventually periodic.
4. `binary_irrational_of_arith_zeros`: combining (2) and (3) proves `U` has no rational representation `(p, q)`.
-/

namespace Erdos168

private theorem pigeonhole_le : ∀ (k : Nat) (f : Nat → Nat),
    (∀ i, i ≤ k → f i < k) → ∃ i j : Nat, i < j ∧ j ≤ k ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (by omega)
  | k + 1, f, hf => by
    classical
    by_cases hhit : ∃ i, i ≤ k + 1 ∧ f i = k
    · rcases hhit with ⟨i0, hi0, hfi0⟩
      by_cases hhit2 : ∃ j, j ≤ k + 1 ∧ j ≠ i0 ∧ f j = k
      · rcases hhit2 with ⟨j, hj, _, hfj⟩
        by_cases hij : i0 < j
        · exact ⟨i0, j, hij, hj, by rw [hfi0, hfj]⟩
        · exact ⟨j, i0, by omega, hi0, by rw [hfi0, hfj]⟩
      · have huniq : ∀ j, j ≤ k + 1 → f j = k → j = i0 := by
          intro j hj hfj
          exact Classical.byContradiction fun hne => hhit2 ⟨j, hj, hne, hfj⟩
        let g : Nat → Nat := fun i => if i < i0 then f i else f (i + 1)
        have hg : ∀ i, i ≤ k → g i < k := by
          intro i hik
          dsimp [g]
          by_cases hilt : i < i0
          · simp [hilt]
            have hlt : f i < k + 1 := hf i (by omega)
            have hne : f i ≠ k := fun heq => by
              have := huniq i (by omega) heq
              omega
            omega
          · simp [hilt]
            have hlt : f (i + 1) < k + 1 := hf (i + 1) (by omega)
            have hne : f (i + 1) ≠ k := fun heq => by
              have := huniq (i + 1) (by omega) heq
              omega
            omega
        rcases pigeonhole_le k g hg with ⟨u, v, huv, hvk, hguv⟩
        dsimp [g] at hguv
        by_cases hu : u < i0 <;> by_cases hv : v < i0
        · simp [hu, hv] at hguv
          exact ⟨u, v, huv, by omega, hguv⟩
        · simp [hu, hv] at hguv
          exact ⟨u, v + 1, by omega, by omega, hguv⟩
        · omega
        · simp [hu, hv] at hguv
          exact ⟨u + 1, v + 1, by omega, by omega, hguv⟩
    · have hf' : ∀ i, i ≤ k → f i < k := by
        intro i hik
        have hlt : f i < k + 1 := hf i (by omega)
        have hne : f i ≠ k := fun heq => hhit ⟨i, by omega, heq⟩
        omega
      rcases pigeonhole_le k f hf' with ⟨i, j, hij, hjk, heq⟩
      exact ⟨i, j, hij, by omega, heq⟩

/-- Finite pigeonhole principle: any `f : Nat → Nat` bounded by `q ≥ 1` repeats within `q` steps. -/
theorem pigeonhole_nat (f : Nat → Nat) (q : Nat) (_hq : 1 ≤ q) (hf : ∀ n, f n < q) :
    ∃ m P : Nat, 1 ≤ P ∧ f m = f (m + P) := by
  rcases pigeonhole_le q f (fun i _ => hf i) with ⟨i, j, hij, _, heq⟩
  have hsum : i + (j - i) = j := by omega
  refine ⟨i, j - i, by omega, ?_⟩
  rw [hsum]
  exact heq

/-- Binary tail remainder `rem n = p * 2^n - q * digitsVal 2 d n`. -/
def binRem (a : Nat → Nat) (p : Int) (q : Nat) (n : Nat) : Int :=
  p * (2 : Int) ^ n - (q : Int) * digitsVal 2 (fun i => (a i : Int)) n

theorem binRem_succ (a : Nat → Nat) (p : Int) (q : Nat) (n : Nat) :
    binRem a p q (n + 1) = 2 * binRem a p q n - (q : Int) * (a n : Int) := by
  unfold binRem
  rw [digitsVal]
  have hpow : (2 : Int) ^ (n + 1) = 2 * (2 : Int) ^ n := by rw [Int.pow_succ, Int.mul_comm]
  rw [hpow, Int.mul_add]
  have hp : p * (2 * (2 : Int) ^ n) = 2 * (p * (2 : Int) ^ n) := by ac_rfl
  have ha : (q : Int) * (2 * digitsVal 2 (fun i => (a i : Int)) n) =
      2 * ((q : Int) * digitsVal 2 (fun i => (a i : Int)) n) := by ac_rfl
  rw [hp, ha]
  omega

private theorem binRem_ne_zero (a : Nat → Nat) (ha : ∀ n, a n ≤ 1)
    (h1 : ∀ N, ∃ n, N ≤ n ∧ a n = 1) (p : Int) (q : Nat) (hq : 1 ≤ q)
    (hbd : ∀ n, 0 ≤ binRem a p q n ∧ binRem a p q n ≤ (q : Int)) :
    ∀ n, binRem a p q n ≠ 0 := by
  intro n hz
  have hstep_zero : ∀ m, binRem a p q m = 0 → binRem a p q (m + 1) = 0 ∧ a m = 0 := by
    intro m hm
    have hsucc := binRem_succ a p q m
    have h0 := (hbd (m + 1)).1
    have ham_le : a m ≤ 1 := ha m
    have ham0 : a m = 0 := by
      by_cases hzero : a m = 0
      · exact hzero
      · have ham1 : a m = 1 := by omega
        rw [hm, ham1] at hsucc
        have hq1 : (q : Int) * ((1 : Nat) : Int) = (q : Int) := by simp
        omega
    have hm1 : binRem a p q (m + 1) = 0 := by
      rw [hm, ham0] at hsucc
      simp at hsucc
      exact hsucc
    exact ⟨hm1, ham0⟩
  have hrem_zero : ∀ k, binRem a p q (n + k) = 0 := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have hadd : n + (k + 1) = (n + k) + 1 := by omega
      rw [hadd]
      exact (hstep_zero (n + k) ih).1
  rcases h1 n with ⟨m, hnm, hm1⟩
  have hrm : binRem a p q m = 0 := by
    have hmn_eq : n + (m - n) = m := by omega
    rw [← hmn_eq]
    exact hrem_zero (m - n)
  have hm0 := (hstep_zero m hrm).2
  omega

private theorem binRem_ne_q (a : Nat → Nat) (ha : ∀ n, a n ≤ 1)
    (h0 : ∀ N, ∃ n, N ≤ n ∧ a n = 0) (p : Int) (q : Nat) (hq : 1 ≤ q)
    (hbd : ∀ n, 0 ≤ binRem a p q n ∧ binRem a p q n ≤ (q : Int)) :
    ∀ n, binRem a p q n ≠ (q : Int) := by
  intro n hqeq
  have hstep_q : ∀ m, binRem a p q m = (q : Int) → binRem a p q (m + 1) = (q : Int) ∧ a m = 1 := by
    intro m hm
    have hsucc := binRem_succ a p q m
    have hhi := (hbd (m + 1)).2
    have ham_le : a m ≤ 1 := ha m
    have ham1 : a m = 1 := by
      by_cases hone : a m = 1
      · exact hone
      · have ham0 : a m = 0 := by omega
        rw [hm, ham0] at hsucc
        simp at hsucc
        omega
    have hm1 : binRem a p q (m + 1) = (q : Int) := by
      rw [hm, ham1] at hsucc
      have hq1 : (q : Int) * ((1 : Nat) : Int) = (q : Int) := by simp
      omega
    exact ⟨hm1, ham1⟩
  have hrem_q : ∀ k, binRem a p q (n + k) = (q : Int) := by
    intro k
    induction k with
    | zero => simpa using hqeq
    | succ k ih =>
      have hadd : n + (k + 1) = (n + k) + 1 := by omega
      rw [hadd]
      exact (hstep_q (n + k) ih).1
  rcases h0 n with ⟨m, hnm, hm0⟩
  have hmq : binRem a p q m = (q : Int) := by
    have hmn_eq : n + (m - n) = m := by omega
    rw [← hmn_eq]
    exact hrem_q (m - n)
  have hm1 := (hstep_q m hmq).2
  omega

/-- If `a : Nat → {0, 1}` has infinitely many `0`s and `1`s and a rational representation `(p, q)`,
    then `a` is eventually periodic. -/
theorem binary_rational_eventually_periodic (a : Nat → Nat) (ha : ∀ n, a n ≤ 1)
    (h0 : ∀ N, ∃ n, N ≤ n ∧ a n = 0) (h1 : ∀ N, ∃ n, N ≤ n ∧ a n = 1)
    (p : Int) (q : Nat) (hq : 1 ≤ q)
    (hbd : ∀ n, 0 ≤ binRem a p q n ∧ binRem a p q n ≤ (q : Int)) :
    ∃ m P : Nat, 1 ≤ P ∧ ∀ n, m ≤ n → a (n + P) = a n := by
  have hne0 := binRem_ne_zero a ha h1 p q hq hbd
  have hneq := binRem_ne_q a ha h0 p q hq hbd
  have hstrict : ∀ n, 1 ≤ binRem a p q n ∧ binRem a p q n < (q : Int) := by
    intro n
    have hb := hbd n
    have hnz := hne0 n
    have hnq := hneq n
    omega
  have hdet : ∀ n, a n = (if (q : Int) ≤ 2 * binRem a p q n then 1 else 0) := by
    intro n
    have hs := hstrict (n + 1)
    have hsucc := binRem_succ a p q n
    have han := ha n
    by_cases hle : (q : Int) ≤ 2 * binRem a p q n
    · simp only [hle, ↓reduceIte]
      by_cases hone : a n = 1
      · exact hone
      · have ha0 : a n = 0 := by omega
        rw [ha0] at hsucc
        simp at hsucc
        omega
    · simp only [hle, ↓reduceIte]
      by_cases hzero : a n = 0
      · exact hzero
      · have ha1 : a n = 1 := by omega
        rw [ha1] at hsucc
        have hq1 : (q : Int) * ((1 : Nat) : Int) = (q : Int) := by simp
        omega
  let f : Nat → Nat := fun n => (binRem a p q n).toNat
  have hf : ∀ n, f n < q := by
    intro n
    have hs := hstrict n
    dsimp [f]
    omega
  rcases pigeonhole_nat f q hq hf with ⟨m, P, hP, hfm⟩
  have hrem_eq : binRem a p q m = binRem a p q (m + P) := by
    have hs1 := hstrict m
    have hs2 := hstrict (m + P)
    dsimp [f] at hfm
    omega
  have hshift : ∀ k, binRem a p q (m + k) = binRem a p q (m + k + P) ∧ a (m + k) = a (m + k + P) := by
    intro k
    induction k with
    | zero =>
      have haeq : a m = a (m + P) := by rw [hdet m, hdet (m + P), hrem_eq]
      exact ⟨hrem_eq, haeq⟩
    | succ k ih =>
      have h1_eq : m + (k + 1) = (m + k) + 1 := by omega
      have h2_eq : m + (k + 1) + P = (m + k + P) + 1 := by omega
      have hr_succ : binRem a p q (m + (k + 1)) = binRem a p q (m + (k + 1) + P) := by
        rw [h2_eq, h1_eq, binRem_succ, binRem_succ, ih.1, ih.2]
      have ha_succ : a (m + (k + 1)) = a (m + (k + 1) + P) := by
        rw [hdet (m + (k + 1)), hdet (m + (k + 1) + P), hr_succ]
      exact ⟨hr_succ, ha_succ⟩
  refine ⟨m, P, hP, ?_⟩
  intro n hmn
  have hres := (hshift (n - m)).2
  have heq1 : m + (n - m) = n := by omega
  have heq2 : m + (n - m) + P = n + P := by omega
  simpa [heq1, heq2] using hres.symm

/-- If `a` has infinitely many `1`s and hits `0` arbitrarily late in every arithmetic
    progression `r + k * P` (`1 ≤ P`), then `a` is not eventually periodic. -/
theorem not_eventually_periodic_of_arith_zeros (a : Nat → Nat)
    (h1 : ∀ N, ∃ n, N ≤ n ∧ a n = 1)
    (hzeros : ∀ P r N : Nat, 1 ≤ P → ∃ k, N ≤ k ∧ a (r + k * P) = 0) :
    ¬ ∃ m P : Nat, 1 ≤ P ∧ ∀ n, m ≤ n → a (n + P) = a n := by
  rintro ⟨m, P, hP, hper⟩
  rcases h1 m with ⟨n0, hmn0, hn0_one⟩
  have hconst_one : ∀ k : Nat, a (n0 + k * P) = 1 := by
    intro k
    induction k with
    | zero => simpa using hn0_one
    | succ k ih =>
      have heq : n0 + (k + 1) * P = (n0 + k * P) + P := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [heq, hper (n0 + k * P) (by omega), ih]
  rcases hzeros P n0 0 hP with ⟨k, _, hk0⟩
  have hk1 := hconst_one k
  omega

/-- Combined irrationality theorem for binary expansions (`note.md` Steps 5–6):
    infinitely many `1`s + `0`s arbitrarily late along every arithmetic progression `r + k * P`
    imply no rational `(p, q)` can represent `a`. -/
theorem binary_irrational_of_arith_zeros (a : Nat → Nat) (ha : ∀ n, a n ≤ 1)
    (h1 : ∀ N, ∃ n, N ≤ n ∧ a n = 1)
    (hzeros : ∀ P r N : Nat, 1 ≤ P → ∃ k, N ≤ k ∧ a (r + k * P) = 0) :
    ¬ ∃ (p : Int) (q : Nat), 1 ≤ q ∧
      ∀ n, 0 ≤ binRem a p q n ∧ binRem a p q n ≤ (q : Int) := by
  have h0 : ∀ N, ∃ n, N ≤ n ∧ a n = 0 := by
    intro N
    rcases hzeros 1 N 0 (by omega) with ⟨k, _, hk0⟩
    refine ⟨N + k * 1, by omega, hk0⟩
  rintro ⟨p, q, hq, hbd⟩
  have hev := binary_rational_eventually_periodic a ha h0 h1 p q hq hbd
  exact not_eventually_periodic_of_arith_zeros a h1 hzeros hev

end Erdos168
