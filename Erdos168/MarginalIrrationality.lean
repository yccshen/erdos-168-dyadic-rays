import Erdos168.BMCBridge

/-!
# 1D Marginal Irrationality & 2-Color Algebraic Collapse (Rounds 8–10)

Formalizes in pure `Init`:
1. **2-Color Exact Algebraic Collapse (Round 8)**:
   - `walk2_shift`: `d_{(vm2, d0)}(u) = d_{(vm2, 0)}(u) + (-1)^u * d0`.
   - `walk2_complement_sum`: `d_{(0,0)}(u) + d_{(1,0)}(u) = (u mod 2 : Int)`.
2. **Base-`B` Carry-Free Periodic-Gap Irrationality Criterion (Rounds 9–10)**:
   - `digitsVal_eq_of_eq_lt`: matching prefixes `< N` yield identical scaled integer values `S_B(d, N)`.
   - `tail_bound_int`: `0 ≤ S_B(d, N + k) - S_B(d, N) * B^k ≤ B^k - 1`.
   - `periodic_rat_bound`: any `P`-periodic sequence `e` satisfies `0 ≤ S_B(e, P) * B^M - (B^P - 1) * S_B(e, M) ≤ B^P - 1`.
   - `carry_free_gap_lower_bound`: a mismatch at `N` plus a single non-max-carry index `j > N` forces `|S_B(d1, M) - S_B(d2, M)| ≥ B^(M - 1 - j)` for all `M > j`.
   - `no_rational_representation_of_periodic_gap`: if for every gap `G`, `d` has a `P`-periodic `{0..B-1}` approximation agreeing on `< N` with `N ≥ P + G`, differing at `N` with a carry-free witness `j > N`, then `d` admits NO rational expansion `(p, q)` in base `B`.
-/

namespace Erdos168

/-- Alternating 1D discrepancy walk `d(u+1) = -d(u) + f(u)` starting from `d0`. -/
def walk2 (f : Nat → Int) (d0 : Int) : Nat → Int
  | 0 => d0
  | u + 1 => -walk2 f d0 u + f u

/-- Exact initial-value shift law: `walk2 f d0 u = walk2 f 0 u + (-1)^u * d0`. -/
theorem walk2_shift (f : Nat → Int) (d0 : Int) (u : Nat) :
    walk2 f d0 u = walk2 f 0 u + (if u % 2 = 0 then d0 else -d0) := by
  induction u with
  | zero =>
    simp [walk2]
  | succ u ih =>
    rw [walk2, walk2, ih]
    by_cases h0 : u % 2 = 0
    · have h1 : (u + 1) % 2 ≠ 0 := by omega
      simp [h0, h1]
      omega
    · have h1 : (u + 1) % 2 = 0 := by omega
      simp [h0, h1]
      omega

/-- Exact parity-complement sum: if `f u + g u = 1`, then `walk2 f 0 u + walk2 g 0 u = u % 2`. -/
theorem walk2_complement_sum (f g : Nat → Int) (hcomp : ∀ u, f u + g u = 1) (u : Nat) :
    walk2 f 0 u + walk2 g 0 u = ((u % 2 : Nat) : Int) := by
  induction u with
  | zero =>
    simp [walk2]
  | succ u ih =>
    have hfg := hcomp u
    rw [walk2, walk2]
    have hmod : ((u + 1) % 2 : Nat) = 1 - u % 2 := by omega
    have hmod_int : (((u + 1) % 2 : Nat) : Int) = 1 - ((u % 2 : Nat) : Int) := by omega
    rw [hmod_int]
    omega

/-- Scaled base-`B` integer value of the first `N` digits: `∑_{i=0}^{N-1} d(i) * B^{N-1-i}`. -/
def digitsVal (B : Int) (d : Nat → Int) : Nat → Int
  | 0 => 0
  | N + 1 => B * digitsVal B d N + d N

theorem digitsVal_eq_of_eq_lt (B : Int) (d1 d2 : Nat → Int) (N : Nat)
    (h : ∀ i, i < N → d1 i = d2 i) :
    digitsVal B d1 N = digitsVal B d2 N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [digitsVal, digitsVal, ih (fun i hi => h i (by omega)), h N (by omega)]

theorem digitsVal_periodic_shift (B : Int) (e : Nat → Int) (P : Nat)
    (hper : ∀ i, e (i + P) = e i) (M : Nat) :
    digitsVal B e (M + P) = digitsVal B e P * B ^ M + digitsVal B e M := by
  induction M with
  | zero =>
    simp [digitsVal]
  | succ M ih =>
    have hadd : M + 1 + P = (M + P) + 1 := by omega
    rw [hadd, digitsVal, ih, digitsVal, hper M]
    have hpow : B ^ (M + 1) = B * B ^ M := by rw [Int.pow_succ, Int.mul_comm]
    rw [hpow, Int.mul_add]
    have hassoc : B * (digitsVal B e P * B ^ M) = digitsVal B e P * (B * B ^ M) := by ac_rfl
    rw [hassoc]
    omega

theorem tail_bound_int (B : Int) (hB : 2 ≤ B) (d : Nat → Int)
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ B - 1) (N k : Nat) :
    0 ≤ digitsVal B d (N + k) - digitsVal B d N * B ^ k ∧
    digitsVal B d (N + k) - digitsVal B d N * B ^ k ≤ B ^ k - 1 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hadd : N + (k + 1) = (N + k) + 1 := by omega
    rw [hadd, digitsVal]
    have hpow : B ^ (k + 1) = B * B ^ k := by rw [Int.pow_succ, Int.mul_comm]
    have hmul : digitsVal B d N * B ^ (k + 1) = B * (digitsVal B d N * B ^ k) := by
      rw [hpow]; ac_rfl
    have hrel : digitsVal B d (N + k) =
        (digitsVal B d (N + k) - digitsVal B d N * B ^ k) + digitsVal B d N * B ^ k := by omega
    have hr0 := ih.1
    have hr1 := ih.2
    have hB0 : 0 ≤ B := by omega
    have hm1 : 0 ≤ B * (digitsVal B d (N + k) - digitsVal B d N * B ^ k) :=
      Int.mul_nonneg hB0 hr0
    have hm2 : B * (digitsVal B d (N + k) - digitsVal B d N * B ^ k) ≤ B * (B ^ k - 1) :=
      Int.mul_le_mul_of_nonneg_left hr1 hB0
    have hm2_exp : B * (B ^ k - 1) = B ^ (k + 1) - B := by
      rw [Int.mul_sub, Int.mul_one, hpow]
    have hd_lo := hd0 (N + k)
    have hd_hi := hd1 (N + k)
    have hstep_eq : B * digitsVal B d (N + k) + d (N + k) - digitsVal B d N * B ^ (k + 1) =
        B * (digitsVal B d (N + k) - digitsVal B d N * B ^ k) + d (N + k) := by
      rw [hmul, Int.mul_sub]
      omega
    rw [hstep_eq]
    omega

/-- For any `P`-periodic sequence `e`, `0 ≤ S_B(e, P) * B^M - (B^P - 1) * S_B(e, M) ≤ B^P - 1`. -/
theorem periodic_rat_bound (B : Int) (hB : 2 ≤ B) (e : Nat → Int)
    (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ B - 1)
    (P : Nat) (hper : ∀ i, e (i + P) = e i) (M : Nat) :
    0 ≤ digitsVal B e P * B ^ M - (B ^ P - 1) * digitsVal B e M ∧
    digitsVal B e P * B ^ M - (B ^ P - 1) * digitsVal B e M ≤ B ^ P - 1 := by
  have htb := tail_bound_int B hB e he0 he1 M P
  rw [digitsVal_periodic_shift B e P hper M] at htb
  have heq : digitsVal B e P * B ^ M + digitsVal B e M - digitsVal B e M * B ^ P =
      digitsVal B e P * B ^ M - (B ^ P - 1) * digitsVal B e M := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm (B ^ P) (digitsVal B e M)]
    omega
  rw [heq] at htb
  exact htb

private theorem carry_free_pos_lower_bound (B : Int) (hB : 2 ≤ B) (d1 d2 : Nat → Int)
    (hd10 : ∀ i, 0 ≤ d1 i) (_hd11 : ∀ i, d1 i ≤ B - 1)
    (_hd20 : ∀ i, 0 ≤ d2 i) (hd21 : ∀ i, d2 i ≤ B - 1)
    (N j : Nat) (hj : N < j)
    (heq : ∀ i, i < N → d1 i = d2 i)
    (hpos : d1 N > d2 N)
    (hcf : ¬ (d1 j = 0 ∧ d2 j = B - 1)) :
    ∀ M, j < M → digitsVal B d1 M - digitsVal B d2 M ≥ B ^ (M - 1 - j) := by
  have hstep : ∀ i, digitsVal B d1 (i + 1) - digitsVal B d2 (i + 1) =
      B * (digitsVal B d1 i - digitsVal B d2 i) + (d1 i - d2 i) := by
    intro i; rw [digitsVal, digitsVal, Int.mul_sub]; omega
  have h_ge_one : ∀ t, N + 1 ≤ t → t ≤ j → digitsVal B d1 t - digitsVal B d2 t ≥ 1 := by
    intro t ht1 ht2
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases htn : t = N
      · subst htn
        rw [hstep, digitsVal_eq_of_eq_lt B d1 d2 t heq]
        omega
      · have ih1 := ih (by omega) (by omega)
        rw [hstep]
        have hBm : B * 1 ≤ B * (digitsVal B d1 t - digitsVal B d2 t) :=
          Int.mul_le_mul_of_nonneg_left ih1 (by omega)
        have hdl := hd10 t
        have hdh := hd21 t
        omega
  have hj_plus1 : digitsVal B d1 (j + 1) - digitsVal B d2 (j + 1) ≥ 2 := by
    have hj1 := h_ge_one j (by omega) (by omega)
    rw [hstep]
    have hBm : B * 1 ≤ B * (digitsVal B d1 j - digitsVal B d2 j) :=
      Int.mul_le_mul_of_nonneg_left hj1 (by omega)
    have h1l := hd10 j
    have h2h := hd21 j
    have hgap : d1 j - d2 j ≥ -(B - 2) := by
      by_cases hz : d1 j = 0
      · have hne : d2 j ≠ B - 1 := fun h => hcf ⟨hz, h⟩
        omega
      · omega
    omega
  have h_pow : ∀ m : Nat, digitsVal B d1 (j + 1 + m) - digitsVal B d2 (j + 1 + m) ≥ B ^ m + 1 := by
    intro m
    induction m with
    | zero => simpa using hj_plus1
    | succ m ih =>
      have hadd : j + 1 + (m + 1) = (j + 1 + m) + 1 := by omega
      rw [hadd, hstep]
      have hBm : B * (B ^ m + 1) ≤ B * (digitsVal B d1 (j + 1 + m) - digitsVal B d2 (j + 1 + m)) :=
        Int.mul_le_mul_of_nonneg_left ih (by omega)
      have hpow : B ^ (m + 1) = B * B ^ m := by rw [Int.pow_succ, Int.mul_comm]
      have hexp : B * (B ^ m + 1) = B ^ (m + 1) + B := by
        rw [Int.mul_add, Int.mul_one, hpow]
      have h1l := hd10 (j + 1 + m)
      have h2h := hd21 (j + 1 + m)
      omega
  intro M hM
  have hMeq : M = j + 1 + (M - 1 - j) := by omega
  have hres := h_pow (M - 1 - j)
  rw [← hMeq] at hres
  omega

/-- Symmetric carry-free separation lower bound in pure `Int` form. -/
theorem carry_free_gap_lower_bound (B : Int) (hB : 2 ≤ B) (d1 d2 : Nat → Int)
    (hd10 : ∀ i, 0 ≤ d1 i) (hd11 : ∀ i, d1 i ≤ B - 1)
    (hd20 : ∀ i, 0 ≤ d2 i) (hd21 : ∀ i, d2 i ≤ B - 1)
    (N j : Nat) (hj : N < j)
    (heq : ∀ i, i < N → d1 i = d2 i)
    (_hne : d1 N ≠ d2 N)
    (hcf : (d1 N > d2 N ∧ ¬ (d1 j = 0 ∧ d2 j = B - 1)) ∨
           (d2 N > d1 N ∧ ¬ (d2 j = 0 ∧ d1 j = B - 1))) :
    ∀ M, j < M →
      B ^ (M - 1 - j) ≤ digitsVal B d1 M - digitsVal B d2 M ∨
      B ^ (M - 1 - j) ≤ -(digitsVal B d1 M - digitsVal B d2 M) := by
  intro M hM
  rcases hcf with ⟨hgt, hnw⟩ | ⟨hgt, hnw⟩
  · left
    exact carry_free_pos_lower_bound B hB d1 d2 hd10 hd11 hd20 hd21 N j hj heq hgt hnw M hM
  · right
    have heq2 : ∀ i, i < N → d2 i = d1 i := fun i hi => (heq i hi).symm
    have hpos := carry_free_pos_lower_bound B hB d2 d1 hd20 hd21 hd10 hd11 N j hj heq2 hgt hnw M hM
    omega

private theorem pow_int_unbounded (B : Int) (hB : 2 ≤ B) (C : Int) :
    ∃ K : Nat, C < B ^ K := by
  have h1 : ∀ k : Nat, (k : Int) < B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : B ^ (k + 1) = B * B ^ k := by rw [Int.pow_succ, Int.mul_comm]
      have hBpos : 0 ≤ B ^ k := Int.pow_nonneg (by omega)
      have hmul : 2 * B ^ k ≤ B * B ^ k := Int.mul_le_mul_of_nonneg_right hB hBpos
      omega
  refine ⟨C.natAbs + 1, ?_⟩
  have hk := h1 (C.natAbs + 1)
  omega

private theorem pow_int_mono (B : Int) (hB : 2 ≤ B) (a b : Nat) (hab : a ≤ b) :
    B ^ a ≤ B ^ b := by
  have hstep : ∀ k, B ^ a ≤ B ^ (a + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hadd : a + (k + 1) = (a + k) + 1 := by omega
      have hpow : B ^ ((a + k) + 1) = B * B ^ (a + k) := by rw [Int.pow_succ, Int.mul_comm]
      have hm := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ B) (Int.pow_nonneg (by omega) : 0 ≤ B ^ (a + k))
      rw [hadd, hpow]; omega
  have hsp : b = a + (b - a) := by omega
  rw [hsp]
  exact hstep (b - a)

/-- **Base-`B` Carry-Free Periodic-Gap Irrationality Engine**:
    If for every gap `G`, the digit sequence `d` can be matched up to `< N` (`N ≥ P + G`)
    by a `P`-periodic sequence `e` (`P ≥ 1`) with mismatch at `N` and a carry-free witness `j > N`,
    then `d` cannot represent any rational number `p / q` (`q ≥ 1`). -/
theorem no_rational_representation_of_periodic_gap
    (B : Int) (hB : 2 ≤ B) (d : Nat → Int)
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ B - 1)
    (happrox : ∀ G : Nat, ∃ (e : Nat → Int) (P N j : Nat),
      1 ≤ P ∧ P + G ≤ N ∧ N < j ∧
      (∀ i, 0 ≤ e i) ∧ (∀ i, e i ≤ B - 1) ∧ (∀ i, e (i + P) = e i) ∧
      (∀ i, i < N → d i = e i) ∧ d N ≠ e N ∧
      ((d N > e N ∧ ¬ (d j = 0 ∧ e j = B - 1)) ∨
       (e N > d N ∧ ¬ (e j = 0 ∧ d j = B - 1)))) :
    ¬ ∃ (p : Int) (q : Nat), 1 ≤ q ∧
      ∀ M : Nat, -(q : Int) ≤ (q : Int) * digitsVal B d M - p * B ^ M ∧
                 (q : Int) * digitsVal B d M - p * B ^ M ≤ (q : Int) := by
  rintro ⟨p, q, hq, hrat⟩
  rcases pow_int_unbounded B hB (2 * (q : Int) + 1) with ⟨G, hG⟩
  rcases happrox G with ⟨e, P, N, j, hP1, hGN, hNj, he0, he1, hper, heq, hne, hcf⟩
  have hBP_ge_B : B ≤ B ^ P := by
    have h1 := pow_int_mono B hB 1 P hP1
    have hb1 : B ^ 1 = B := by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
    omega
  have hdenP_pos : 1 ≤ B ^ P - 1 := by omega
  have hqd_comm : (B ^ P - 1) * (q : Int) = (q : Int) * (B ^ P - 1) := Int.mul_comm _ _
  have hqden_pos : 1 ≤ (q : Int) * (B ^ P - 1) := by
    have hq1 : (1 : Int) ≤ (q : Int) := by omega
    have hm := Int.mul_le_mul hq1 hdenP_pos (by omega) (by omega)
    omega
  -- Prove p * (B^P - 1) ≠ digitsVal B e P * q by comparing at large M = j + 1 + K0
  have hdiff_nonzero : p * (B ^ P - 1) ≠ digitsVal B e P * (q : Int) := by
    intro hcross
    rcases pow_int_unbounded B hB (2 * (q : Int) * (B ^ P - 1) + 1) with ⟨K0, hK0⟩
    let M : Nat := j + 1 + K0
    have hMgt : j < M := by omega
    have hgap := carry_free_gap_lower_bound B hB d e hd0 hd1 he0 he1 N j hNj heq hne hcf M hMgt
    have hr1 := hrat M
    have hr2 := periodic_rat_bound B hB e he0 he1 P hper M
    have hcomb : (q : Int) * (B ^ P - 1) * (digitsVal B d M - digitsVal B e M) =
        (B ^ P - 1) * ((q : Int) * digitsVal B d M - p * B ^ M) +
        (q : Int) * (digitsVal B e P * B ^ M - (B ^ P - 1) * digitsVal B e M) := by
      have t1 : (q : Int) * (B ^ P - 1) * digitsVal B d M =
          (B ^ P - 1) * ((q : Int) * digitsVal B d M) := by ac_rfl
      have t2 : (q : Int) * (B ^ P - 1) * digitsVal B e M =
          (q : Int) * ((B ^ P - 1) * digitsVal B e M) := by ac_rfl
      have t3 : (B ^ P - 1) * (p * B ^ M) = (p * (B ^ P - 1)) * B ^ M := by ac_rfl
      have t4 : (q : Int) * (digitsVal B e P * B ^ M) =
          (digitsVal B e P * (q : Int)) * B ^ M := by ac_rfl
      rw [Int.mul_sub ((q : Int) * (B ^ P - 1)), t1, t2,
          Int.mul_sub (B ^ P - 1), Int.mul_sub (q : Int), t3, t4, hcross]
      omega
    have hbd1 : -((B ^ P - 1) * (q : Int)) ≤ (B ^ P - 1) * ((q : Int) * digitsVal B d M - p * B ^ M) ∧
        (B ^ P - 1) * ((q : Int) * digitsVal B d M - p * B ^ M) ≤ (B ^ P - 1) * (q : Int) := by
      constructor
      · have hmul := Int.mul_le_mul_of_nonneg_left hr1.1 (by omega : 0 ≤ B ^ P - 1)
        have hneg : (B ^ P - 1) * -(q : Int) = -((B ^ P - 1) * (q : Int)) := Int.mul_neg _ _
        omega
      · exact Int.mul_le_mul_of_nonneg_left hr1.2 (by omega : 0 ≤ B ^ P - 1)
    have hbd2 : 0 ≤ (q : Int) * (digitsVal B e P * B ^ M - (B ^ P - 1) * digitsVal B e M) ∧
        (q : Int) * (digitsVal B e P * B ^ M - (B ^ P - 1) * digitsVal B e M) ≤ (q : Int) * (B ^ P - 1) := by
      constructor
      · exact Int.mul_nonneg (by omega : (0 : Int) ≤ q) hr2.1
      · exact Int.mul_le_mul_of_nonneg_left hr2.2 (by omega : (0 : Int) ≤ q)
    have hK0_eq : M - 1 - j = K0 := by omega
    rw [hK0_eq] at hgap
    have hgap_mul : (q : Int) * (B ^ P - 1) * B ^ K0 ≤ 2 * ((q : Int) * (B ^ P - 1)) := by
      rcases hgap with hpos | hneg
      · have hm := Int.mul_le_mul_of_nonneg_left hpos (by omega : 0 ≤ (q : Int) * (B ^ P - 1))
        omega
      · have hm := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ (q : Int) * (B ^ P - 1))
        have hn : (q : Int) * (B ^ P - 1) * -(digitsVal B d M - digitsVal B e M) =
            -((q : Int) * (B ^ P - 1) * (digitsVal B d M - digitsVal B e M)) := Int.mul_neg _ _
        omega
    have hstrict : 2 * ((q : Int) * (B ^ P - 1)) < (q : Int) * (B ^ P - 1) * B ^ K0 := by
      have h1 : (q : Int) * (B ^ P - 1) * (2 * (q : Int) * (B ^ P - 1) + 1) <
          (q : Int) * (B ^ P - 1) * B ^ K0 :=
        Int.mul_lt_mul_of_pos_left hK0 (by omega)
      have h2n_eq : 2 * (q : Int) * (B ^ P - 1) = 2 * ((q : Int) * (B ^ P - 1)) := by ac_rfl
      have h2n_pos : 0 ≤ 2 * (q : Int) * (B ^ P - 1) + 1 := by rw [h2n_eq]; omega
      have h2 : 2 * ((q : Int) * (B ^ P - 1)) ≤
          (q : Int) * (B ^ P - 1) * (2 * (q : Int) * (B ^ P - 1) + 1) := by
        have hm := Int.mul_le_mul_of_nonneg_right hqden_pos h2n_pos
        have ha : 2 * ((q : Int) * (B ^ P - 1)) = 2 * (q : Int) * (B ^ P - 1) := by ac_rfl
        omega
      rw [← h2n_eq] at h2
      omega
    omega
  -- Now compare at M = N where digitsVal B d N = digitsVal B e N:
  have hdv_eq := digitsVal_eq_of_eq_lt B d e N heq
  have hr1 := hrat N
  have hr2 := periodic_rat_bound B hB e he0 he1 P hper N
  rw [hdv_eq] at hr1
  have hcross_eq : (digitsVal B e P * (q : Int) - p * (B ^ P - 1)) * B ^ N =
      (B ^ P - 1) * ((q : Int) * digitsVal B e N - p * B ^ N) +
      (q : Int) * (digitsVal B e P * B ^ N - (B ^ P - 1) * digitsVal B e N) := by
    have t1 : (digitsVal B e P * (q : Int) - p * (B ^ P - 1)) * B ^ N =
        (q : Int) * (digitsVal B e P * B ^ N) - (B ^ P - 1) * (p * B ^ N) := by
      rw [Int.sub_mul]
      have a1 : digitsVal B e P * (q : Int) * B ^ N = (q : Int) * (digitsVal B e P * B ^ N) := by ac_rfl
      have a2 : p * (B ^ P - 1) * B ^ N = (B ^ P - 1) * (p * B ^ N) := by ac_rfl
      rw [a1, a2]
    have t2 : (B ^ P - 1) * ((q : Int) * digitsVal B e N) =
        (q : Int) * ((B ^ P - 1) * digitsVal B e N) := by ac_rfl
    rw [t1, Int.mul_sub (B ^ P - 1), Int.mul_sub (q : Int), t2]
    omega
  have hbd1 : -((B ^ P - 1) * (q : Int)) ≤ (B ^ P - 1) * ((q : Int) * digitsVal B e N - p * B ^ N) ∧
      (B ^ P - 1) * ((q : Int) * digitsVal B e N - p * B ^ N) ≤ (B ^ P - 1) * (q : Int) := by
    constructor
    · have hmul := Int.mul_le_mul_of_nonneg_left hr1.1 (by omega : 0 ≤ B ^ P - 1)
      have hneg : (B ^ P - 1) * -(q : Int) = -((B ^ P - 1) * (q : Int)) := Int.mul_neg _ _
      omega
    · exact Int.mul_le_mul_of_nonneg_left hr1.2 (by omega : 0 ≤ B ^ P - 1)
  have hbd2 : 0 ≤ (q : Int) * (digitsVal B e P * B ^ N - (B ^ P - 1) * digitsVal B e N) ∧
      (q : Int) * (digitsVal B e P * B ^ N - (B ^ P - 1) * digitsVal B e N) ≤ (q : Int) * (B ^ P - 1) := by
    constructor
    · exact Int.mul_nonneg (by omega : (0 : Int) ≤ q) hr2.1
    · exact Int.mul_le_mul_of_nonneg_left hr2.2 (by omega : (0 : Int) ≤ q)
  have hBN_pos : 0 ≤ B ^ N := Int.pow_nonneg (by omega)
  have hBN_le : B ^ N ≤ 2 * ((q : Int) * (B ^ P - 1)) := by
    have hcases : 1 ≤ digitsVal B e P * (q : Int) - p * (B ^ P - 1) ∨
        digitsVal B e P * (q : Int) - p * (B ^ P - 1) ≤ -1 := by omega
    rcases hcases with hpos | hneg
    · have hm := Int.mul_le_mul_of_nonneg_right hpos hBN_pos
      have h1 : 1 * B ^ N = B ^ N := Int.one_mul _
      omega
    · have hpos : 1 ≤ -(digitsVal B e P * (q : Int) - p * (B ^ P - 1)) := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hpos hBN_pos
      have hn : -(digitsVal B e P * (q : Int) - p * (B ^ P - 1)) * B ^ N =
          -((digitsVal B e P * (q : Int) - p * (B ^ P - 1)) * B ^ N) := Int.neg_mul _ _
      have h1 : 1 * B ^ N = B ^ N := Int.one_mul _
      omega
  have hN_ge : B ^ (P + G) ≤ B ^ N := pow_int_mono B hB (P + G) N hGN
  have hBPG : B ^ (P + G) = B ^ P * B ^ G := Int.pow_add B P G
  have hmul_strict : B ^ P * (2 * (q : Int) + 1) < B ^ P * B ^ G :=
    Int.mul_lt_mul_of_pos_left hG (by omega)
  have hcmp : 2 * ((q : Int) * (B ^ P - 1)) < B ^ P * (2 * (q : Int) + 1) := by
    have hmul_q : 2 * ((q : Int) * (B ^ P - 1)) ≤ 2 * ((q : Int) * B ^ P) := by
      have hm := Int.mul_le_mul_of_nonneg_left (by omega : B ^ P - 1 ≤ B ^ P) (by omega : 0 ≤ (q : Int))
      omega
    have hadd : B ^ P * (2 * (q : Int) + 1) = B ^ P * (2 * (q : Int)) + B ^ P := by
      rw [Int.mul_add, Int.mul_one]
    have hcomm : 2 * ((q : Int) * B ^ P) = B ^ P * (2 * (q : Int)) := by ac_rfl
    omega
  omega

end Erdos168
