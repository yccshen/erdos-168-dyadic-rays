import Erdos168.SignedExchange

/-!
# Axis Separation Identity & Zero-Rectangle Certification (Ledger A10)

Formalizes:
1. Modulo-3 colour rotations `rotP`, `rotPInv`, `rotPow (k : Int)`.
2. Horizontal and vertical axis prefixes `APref`, `VPref`, cyclic convolution `conv3`,
   and the corner term `cornerQ i k = P^{k-i} (A_i * V_k)`.
3. Exact translation lemma `VPref_add`: `VPref (n + k) = VPref k + P^{-k} (VPref n)`.
4. A10 Axis Separation Theorem (`axis_separation_mod1`):
     `P^{k-i} M(m0 + a*i + b*k) ≡ P^{-i} M(m0 + a*i) + P^k M(m0 + b*k) - M(m0) + Q_{ik} (mod 1)`.
5. 3x3 modulo-3 table `cornerQ_mod3_table` and zero-rectangle certification (`zero_rectangle_cert`).
-/

namespace Erdos168

def Vec3.sub (x y : Vec3) : Vec3 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩

def rotP (v : Vec3) : Vec3 :=
  ⟨v.c2, v.c0, v.c1⟩

def rotPInv (v : Vec3) : Vec3 :=
  ⟨v.c1, v.c2, v.c0⟩

def rotPow (k : Int) (v : Vec3) : Vec3 :=
  let r := k % 3
  if r = 0 then v
  else if r = 1 then rotP v
  else rotPInv v

def modOne (x y : Vec3) : Prop :=
  ∃ k : Int, x.c0 = y.c0 + k ∧ x.c1 = y.c1 + k ∧ x.c2 = y.c2 + k

theorem modOne_refl (x : Vec3) : modOne x x :=
  ⟨0, by omega, by omega, by omega⟩

theorem modOne_symm {x y : Vec3} (h : modOne x y) : modOne y x := by
  rcases h with ⟨k, h0, h1, h2⟩
  exact ⟨-k, by omega, by omega, by omega⟩

theorem modOne_trans {x y z : Vec3} (hxy : modOne x y) (hyz : modOne y z) : modOne x z := by
  rcases hxy with ⟨k1, a0, a1, a2⟩
  rcases hyz with ⟨k2, b0, b1, b2⟩
  exact ⟨k1 + k2, by omega, by omega, by omega⟩

theorem modOne_add {x1 x2 y1 y2 : Vec3} (hx : modOne x1 x2) (hy : modOne y1 y2) :
    modOne (x1.add y1) (x2.add y2) := by
  rcases hx with ⟨k1, a0, a1, a2⟩
  rcases hy with ⟨k2, b0, b1, b2⟩
  refine ⟨k1 + k2, ?_, ?_, ?_⟩ <;> dsimp [Vec3.add] <;> omega

theorem Vec3.add_comm (x y : Vec3) : x.add y = y.add x := by
  cases x; cases y; simp [Vec3.add]; exact ⟨by omega, by omega, by omega⟩

theorem Vec3.add_assoc (x y z : Vec3) : (x.add y).add z = x.add (y.add z) := by
  cases x; cases y; cases z; simp [Vec3.add]; exact ⟨by omega, by omega, by omega⟩

theorem Vec3.add_zero (x : Vec3) : x.add ⟨0, 0, 0⟩ = x := by
  cases x; simp [Vec3.add]

theorem Vec3.zero_add (x : Vec3) : (⟨0, 0, 0⟩ : Vec3).add x = x := by
  cases x; simp [Vec3.add]

theorem rotPow_zero (v : Vec3) : rotPow 0 v = v := by
  simp [rotPow]

theorem rotPow_one (v : Vec3) : rotPow 1 v = rotP v := by
  simp [rotPow]

theorem rotPow_neg_one (v : Vec3) : rotPow (-1) v = rotPInv v := by
  simp [rotPow]

theorem rotPow_mod3 {a b : Int} (h : a % 3 = b % 3) (v : Vec3) : rotPow a v = rotPow b v := by
  simp [rotPow, h]

theorem rotPow_add_exp (a b : Int) (v : Vec3) :
    rotPow (a + b) v = rotPow a (rotPow b v) := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  all_goals
    have hab : (a + b) % 3 = (a % 3 + b % 3) % 3 := by omega
    cases v
    simp [rotPow, rotP, rotPInv, ha, hb, hab]

theorem rotPow_add_vec (k : Int) (x y : Vec3) :
    rotPow k (x.add y) = (rotPow k x).add (rotPow k y) := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with hk | hk | hk <;> cases x <;> cases y <;> simp [rotPow, rotP, rotPInv, Vec3.add, hk]

theorem rotPow_sub_vec (k : Int) (x y : Vec3) :
    rotPow k (x.sub y) = (rotPow k x).sub (rotPow k y) := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with hk | hk | hk <;> cases x <;> cases y <;> simp [rotPow, rotP, rotPInv, Vec3.sub, hk]

theorem modOne_rotPow (k : Int) {x y : Vec3} (h : modOne x y) :
    modOne (rotPow k x) (rotPow k y) := by
  rcases h with ⟨c, h0, h1, h2⟩
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with hk | hk | hk
  · refine ⟨c, ?_, ?_, ?_⟩ <;> simp [rotPow, hk] <;> omega
  · refine ⟨c, ?_, ?_, ?_⟩ <;> simp [rotPow, rotP, hk] <;> omega
  · refine ⟨c, ?_, ?_, ?_⟩ <;> simp [rotPow, rotPInv, hk] <;> omega

def eVec (r : Int) : Vec3 :=
  rotPow r ⟨1, 0, 0⟩

def APref : Nat → Vec3
  | 0 => ⟨0, 0, 0⟩
  | i + 1 => (APref i).add (eVec i)

def VPref : Nat → Vec3
  | 0 => ⟨0, 0, 0⟩
  | k + 1 => (VPref k).add (eVec (-(k : Int)))

def conv3 (u v : Vec3) : Vec3 :=
  ⟨u.c0 * v.c0 + u.c1 * v.c2 + u.c2 * v.c1,
   u.c0 * v.c1 + u.c1 * v.c0 + u.c2 * v.c2,
   u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0⟩

def cornerQ (i k : Nat) : Vec3 :=
  rotPow ((k : Int) - i) (conv3 (APref i) (VPref k))

theorem VPref_succ_shift (n : Nat) :
    VPref (n + 1) = (eVec 0).add (rotPInv (VPref n)) := by
  induction n with
  | zero =>
    simp [VPref, eVec, rotPow, rotPInv, Vec3.add]
  | succ n ih =>
    have hstep : VPref (n + 2) = (VPref (n + 1)).add (eVec (-((n + 1 : Nat) : Int))) := rfl
    rw [hstep]
    have hinv : rotPInv (VPref (n + 1)) = (rotPInv (VPref n)).add (rotPInv (eVec (-(n : Int)))) := by
      have h1 : VPref (n + 1) = (VPref n).add (eVec (-(n : Int))) := rfl
      rw [h1, ← rotPow_neg_one, rotPow_add_vec]
      simp only [rotPow_neg_one]
    rw [ih]
    have he : rotPInv (eVec (-(n : Int))) = eVec (-((n + 1 : Nat) : Int)) := by
      unfold eVec
      rw [← rotPow_neg_one, ← rotPow_add_exp]
      apply rotPow_mod3
      omega
    -- Rewrite RHS using hinv:
    have hrhs : rotPInv ((eVec 0).add (rotPInv (VPref n))) = (rotPInv (VPref n)).add (rotPInv (eVec (-(n : Int)))) := by
      rw [← ih, hinv]
    rw [hrhs, he, Vec3.add_assoc]

theorem APref_succ_shift (i : Nat) :
    APref (i + 1) = (eVec 0).add (rotP (APref i)) := by
  induction i with
  | zero =>
    simp [APref, eVec, rotPow, rotP, Vec3.add]
  | succ i ih =>
    have hstep : APref (i + 2) = (APref (i + 1)).add (eVec ((i + 1 : Nat) : Int)) := rfl
    rw [hstep]
    have hp : rotP (APref (i + 1)) = (rotP (APref i)).add (rotP (eVec i)) := by
      have h1 : APref (i + 1) = (APref i).add (eVec i) := rfl
      rw [h1, ← rotPow_one, rotPow_add_vec]
      simp only [rotPow_one]
    rw [ih]
    have he : rotP (eVec i) = eVec ((i + 1 : Nat) : Int) := by
      unfold eVec
      rw [← rotPow_one, ← rotPow_add_exp]
      apply rotPow_mod3
      omega
    have hrhs : rotP ((eVec 0).add (rotP (APref i))) = (rotP (APref i)).add (rotP (eVec i)) := by
      rw [← ih, hp]
    rw [hrhs, he, Vec3.add_assoc]

theorem VPref_add (n k : Nat) :
    VPref (n + k) = (VPref k).add (rotPow (-(k : Int)) (VPref n)) := by
  induction k with
  | zero =>
    simp [VPref, rotPow_zero, Vec3.zero_add]
  | succ k ih =>
    have hnk : n + (k + 1) = (n + k) + 1 := by omega
    rw [hnk, VPref_succ_shift (n + k), ih, ← rotPow_neg_one, rotPow_add_vec]
    simp only [rotPow_neg_one]
    have hrot : rotPInv (rotPow (-(k : Int)) (VPref n)) = rotPow (-((k + 1 : Nat) : Int)) (VPref n) := by
      rw [← rotPow_neg_one, ← rotPow_add_exp]
      apply rotPow_mod3
      omega
    rw [hrot, ← Vec3.add_assoc, ← VPref_succ_shift k]

theorem conv3_eVec0 (v : Vec3) : conv3 (eVec 0) v = v := by
  cases v
  simp [conv3, eVec, rotPow]

theorem conv3_add_left (u1 u2 v : Vec3) :
    conv3 (u1.add u2) v = (conv3 u1 v).add (conv3 u2 v) := by
  cases u1; cases u2; cases v
  simp only [conv3, Vec3.add, Int.add_mul]
  exact Vec3.mk.injEq .. |>.mpr ⟨by omega, by omega, by omega⟩

theorem conv3_rotP_left (u v : Vec3) :
    conv3 (rotP u) v = rotP (conv3 u v) := by
  cases u; cases v
  simp only [conv3, rotP]
  exact Vec3.mk.injEq .. |>.mpr ⟨by omega, by omega, by omega⟩

theorem conv3_APref_succ (i k : Nat) :
    conv3 (APref (i + 1)) (VPref k) = (rotP (conv3 (APref i) (VPref k))).add (VPref k) := by
  rw [APref_succ_shift, conv3_add_left, conv3_eVec0, conv3_rotP_left, Vec3.add_comm]

theorem axis_separation_unrotated
    (M : Nat → Vec3) (a b m0 : Nat) (hb : b > 0)
    (hrec : ∀ m, m ≥ m0 → modOne (M (m + a)) ((rotP (M m)).add (VPref ((m + a) / b + 1)))) :
    ∀ i k : Nat,
      modOne (M (m0 + a * i + b * k))
             ((((rotPow i (M (m0 + b * k))).add (rotPow (-(k : Int)) (M (m0 + a * i)))).sub
               (rotPow ((i : Int) - k) (M m0))).add (conv3 (APref i) (VPref k))) := by
  intro i k
  induction i with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Int.natCast_zero, Int.zero_sub, rotPow_zero,
               APref, conv3, Int.zero_mul, Int.add_zero]
    have hbase : ∀ x y : Vec3, (((x.add y).sub y).add ⟨0, 0, 0⟩) = x := by
      intro x y; cases x; cases y; simp [Vec3.add, Vec3.sub]
    rw [hbase]
    exact modOne_refl _
  | succ i ih =>
    have hge1 : m0 + a * i + b * k ≥ m0 := Nat.le_trans (Nat.le_add_right m0 _) (Nat.le_add_right _ _)
    have hstep := hrec (m0 + a * i + b * k) hge1
    have hma : m0 + a * (i + 1) + b * k = m0 + a * i + b * k + a := by
      simp only [Nat.mul_add, Nat.mul_one]; omega
    rw [← hma] at hstep
    have hdiv : (m0 + a * (i + 1) + b * k) / b + 1 = ((m0 + a * (i + 1)) / b + 1) + k := by
      have h1 : m0 + a * (i + 1) + b * k = (m0 + a * (i + 1)) + b * k := rfl
      rw [h1, Nat.add_mul_div_left _ _ hb]
      omega
    rw [hdiv, VPref_add] at hstep
    have hPih := modOne_rotPow 1 ih
    simp only [rotPow_one] at hPih
    have hge2 : m0 + a * i ≥ m0 := Nat.le_add_right m0 _
    have haxis := hrec (m0 + a * i) hge2
    have hma2 : m0 + a * (i + 1) = m0 + a * i + a := by
      simp only [Nat.mul_add, Nat.mul_one]; omega
    rw [← hma2] at haxis
    have hKaxis := modOne_rotPow (-(k : Int)) haxis
    rw [rotPow_add_vec, ← rotPow_one, ← rotPow_add_exp] at hKaxis
    have hcomb := modOne_trans hstep (modOne_add hPih (modOne_refl _))
    rcases hcomb with ⟨c1, hc0, hc1, hc2⟩
    rcases hKaxis with ⟨c2, hk0, hk1, hk2⟩
    have hrotP_vec : ∀ x y : Vec3, rotP (x.add y) = (rotP x).add (rotP y) := by
      intro x y; rw [← rotPow_one, rotPow_add_vec, rotPow_one, rotPow_one]
    have hrotP_sub : ∀ x y : Vec3, rotP (x.sub y) = (rotP x).sub (rotP y) := by
      intro x y; rw [← rotPow_one, rotPow_sub_vec, rotPow_one, rotPow_one]
    have hp1 : rotP (rotPow (i : Int) (M (m0 + b * k))) = rotPow ((i + 1 : Nat) : Int) (M (m0 + b * k)) := by
      rw [← rotPow_one, ← rotPow_add_exp]; apply rotPow_mod3; omega
    have hp2 : rotP (rotPow (-(k : Int)) (M (m0 + a * i))) = rotPow (-(k : Int) + 1) (M (m0 + a * i)) := by
      rw [← rotPow_one, ← rotPow_add_exp]; apply rotPow_mod3; omega
    have hp3 : rotP (rotPow ((i : Int) - k) (M m0)) = rotPow (((i + 1 : Nat) : Int) - k) (M m0) := by
      rw [← rotPow_one, ← rotPow_add_exp]; apply rotPow_mod3; omega
    rw [hrotP_vec, hrotP_sub, hrotP_vec, hp1, hp2, hp3] at hc0 hc1 hc2
    rw [conv3_APref_succ]
    refine ⟨c1 - c2, ?_, ?_, ?_⟩
    · dsimp [Vec3.add, Vec3.sub, rotP] at *; omega
    · dsimp [Vec3.add, Vec3.sub, rotP] at *; omega
    · dsimp [Vec3.add, Vec3.sub, rotP] at *; omega

/-- **A10 Axis Separation Theorem**:
    Co-rotated background `P^{k-i} M(m0 + a*i + b*k)` equals the sum of two 1D rotated
    axis values minus `M(m0)` plus the modulo-3 corner term `cornerQ i k`, modulo `(1,1,1)`. -/
theorem axis_separation_mod1
    (M : Nat → Vec3) (a b m0 : Nat) (hb : b > 0)
    (hrec : ∀ m, m ≥ m0 → modOne (M (m + a)) ((rotP (M m)).add (VPref ((m + a) / b + 1)))) :
    ∀ i k : Nat,
      modOne (rotPow ((k : Int) - i) (M (m0 + a * i + b * k)))
             ((((rotPow (-(i : Int)) (M (m0 + a * i))).add (rotPow (k : Int) (M (m0 + b * k)))).sub
               (M m0)).add (cornerQ i k)) := by
  intro i k
  have h := modOne_rotPow ((k : Int) - i) (axis_separation_unrotated M a b m0 hb hrec i k)
  rw [rotPow_add_vec, rotPow_sub_vec, rotPow_add_vec] at h
  have e1 : rotPow ((k : Int) - i) (rotPow (i : Int) (M (m0 + b * k))) = rotPow (k : Int) (M (m0 + b * k)) := by
    rw [← rotPow_add_exp]; apply rotPow_mod3; omega
  have e2 : rotPow ((k : Int) - i) (rotPow (-(k : Int)) (M (m0 + a * i))) = rotPow (-(i : Int)) (M (m0 + a * i)) := by
    rw [← rotPow_add_exp]; apply rotPow_mod3; omega
  have e3 : rotPow ((k : Int) - i) (rotPow ((i : Int) - k) (M m0)) = M m0 := by
    rw [← rotPow_add_exp, ← rotPow_zero (M m0)]; apply rotPow_mod3; omega
  rw [e1, e2, e3] at h
  rcases h with ⟨c, h0, h1, h2⟩
  refine ⟨c, ?_, ?_, ?_⟩ <;> dsimp [Vec3.add, Vec3.sub, cornerQ] at * <;> omega

def cornerQTable (s t : Fin 3) : Vec3 :=
  match s, t with
  | 0, _ => ⟨0, 0, 0⟩
  | 1, 0 => ⟨0, 0, 0⟩
  | 1, 1 => ⟨0, -1, -1⟩
  | 1, 2 => ⟨0, 0, -1⟩
  | 2, 0 => ⟨0, 0, 0⟩
  | 2, 1 => ⟨0, -1, 0⟩
  | 2, 2 => ⟨0, -1, -1⟩

private theorem eVec_add_three_modOne (r : Int) (v : Vec3) :
    modOne (((v.add (eVec r)).add (eVec (r + 1))).add (eVec (r + 2))) v := by
  have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · have hr1 : (r + 1) % 3 = 1 := by omega
    have hr2 : (r + 2) % 3 = 2 := by omega
    refine ⟨1, ?_, ?_, ?_⟩ <;> simp [eVec, rotPow, rotP, rotPInv, hr, hr1, hr2, Vec3.add] <;> omega
  · have hr1 : (r + 1) % 3 = 2 := by omega
    have hr2 : (r + 2) % 3 = 0 := by omega
    refine ⟨1, ?_, ?_, ?_⟩ <;> simp [eVec, rotPow, rotP, rotPInv, hr, hr1, hr2, Vec3.add] <;> omega
  · have hr1 : (r + 1) % 3 = 0 := by omega
    have hr2 : (r + 2) % 3 = 1 := by omega
    refine ⟨1, ?_, ?_, ?_⟩ <;> simp [eVec, rotPow, rotP, rotPInv, hr, hr1, hr2, Vec3.add] <;> omega

theorem APref_modOne_mod3 (i : Nat) :
    modOne (APref i) (APref (i % 3)) := by
  have hind : ∀ n, modOne (APref (n + 3)) (APref n) := by
    intro n
    have h1 : APref (n + 3) = (((APref n).add (eVec n)).add (eVec ((n : Int) + 1))).add (eVec ((n : Int) + 2)) := by
      simp only [APref, Int.natCast_add]; rfl
    rw [h1]
    exact eVec_add_three_modOne n (APref n)
  induction i using Nat.strongRecOn with
  | ind i ih =>
    if h : i < 3 then
      have heq : i % 3 = i := Nat.mod_eq_of_lt h
      rw [heq]; exact modOne_refl _
    else
      have hi3 : i - 3 < i := by omega
      have hstep := hind (i - 3)
      have heq : i - 3 + 3 = i := by omega
      rw [heq] at hstep
      have hmod : (i - 3) % 3 = i % 3 := by omega
      rw [← hmod]
      exact modOne_trans hstep (ih (i - 3) hi3)

theorem VPref_modOne_mod3 (k : Nat) :
    modOne (VPref k) (VPref (k % 3)) := by
  have hind : ∀ n, modOne (VPref (n + 3)) (VPref n) := by
    intro n
    have h1 : VPref (n + 3) = (((VPref n).add (eVec (-((n + 2 : Nat) : Int)))).add
                              (eVec (-((n + 2 : Nat) : Int) + 1))).add
                              (eVec (-((n + 2 : Nat) : Int) + 2)) := by
      have s1 : (-((n + 2 : Nat) : Int)) + 1 = -((n + 1 : Nat) : Int) := by omega
      have s2 : (-((n + 2 : Nat) : Int)) + 2 = -(n : Int) := by omega
      rw [s1, s2]
      have ha : ∀ x a b c : Vec3, (((x.add a).add b).add c) = (((x.add c).add b).add a) := by
        intro x a b c; cases x; cases a; cases b; cases c; simp [Vec3.add]; exact ⟨by omega, by omega, by omega⟩
      rw [ha]
      rfl
    rw [h1]
    exact eVec_add_three_modOne (-((n + 2 : Nat) : Int)) (VPref n)
  induction k using Nat.strongRecOn with
  | ind k ih =>
    if h : k < 3 then
      have heq : k % 3 = k := Nat.mod_eq_of_lt h
      rw [heq]; exact modOne_refl _
    else
      have hk3 : k - 3 < k := by omega
      have hstep := hind (k - 3)
      have heq : k - 3 + 3 = k := by omega
      rw [heq] at hstep
      have hmod : (k - 3) % 3 = k % 3 := by omega
      rw [← hmod]
      exact modOne_trans hstep (ih (k - 3) hk3)

theorem cornerQ_modOne_small :
    ∀ s t : Fin 3, modOne (cornerQ s.val t.val) (cornerQTable s t) := by
  intro s t
  have h : ∀ s t : Fin 3,
      let q := cornerQ s.val t.val
      let c := cornerQTable s t
      q.c1 - q.c0 = c.c1 - c.c0 ∧ q.c2 - q.c0 = c.c2 - c.c0 := by
    decide
  rcases h s t with ⟨h1, h2⟩
  exact ⟨(cornerQ s.val t.val).c0 - (cornerQTable s t).c0, by omega, by omega, by omega⟩

theorem modOne_hasGapTwoMin {x y : Vec3} (hxy : modOne x y) (hy : hasGapTwoMin y) :
    hasGapTwoMin x := by
  rcases hxy with ⟨k, h0, h1, h2⟩
  unfold hasGapTwoMin at *
  omega

private theorem minCoord_rotPow (s : Int) (v : Vec3) :
    (rotPow s v).minCoord = v.minCoord := by
  have hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hs with hs | hs | hs <;> cases v <;>
    simp [rotPow, rotP, rotPInv, Vec3.minCoord, hs] <;>
    repeat' split <;> omega

theorem kappa_rotPow (s : Int) (C H J : Vec3) :
    kappa (rotPow s C) (rotPow s H) (rotPow s J) = kappa C H J := by
  unfold kappa
  rw [← rotPow_add_vec, ← rotPow_add_vec, ← rotPow_add_vec]
  rw [minCoord_rotPow, minCoord_rotPow, minCoord_rotPow, minCoord_rotPow]

/-- **A10 Zero-Rectangle Certification Theorem**:
    If the co-rotated background `B_tilde` matches `B_sum` modulo `(1,1,1)` and `B_sum`
    has `hasGapTwoMin`, then `kappa(B_ij; H, J) = 0`. -/
theorem zero_rectangle_cert
    (k_sub_i : Int) (B_ij B_sum H J : Vec3)
    (hmod : modOne (rotPow k_sub_i B_ij) B_sum)
    (hGap : hasGapTwoMin B_sum)
    (hH : isZeroOne H) (hJ : isZeroOne J) :
    kappa B_ij H J = 0 := by
  have hGapRot := modOne_hasGapTwoMin hmod hGap
  have hHrot : isZeroOne (rotPow k_sub_i H) := by
    have hs : k_sub_i % 3 = 0 ∨ k_sub_i % 3 = 1 ∨ k_sub_i % 3 = 2 := by omega
    unfold isZeroOne at *
    rcases hs with hs | hs | hs <;> simp [rotPow, rotP, rotPInv, hs] <;> omega
  have hJrot : isZeroOne (rotPow k_sub_i J) := by
    have hs : k_sub_i % 3 = 0 ∨ k_sub_i % 3 = 1 ∨ k_sub_i % 3 = 2 := by omega
    unfold isZeroOne at *
    rcases hs with hs | hs | hs <;> simp [rotPow, rotP, rotPInv, hs] <;> omega
  rw [← kappa_rotPow k_sub_i B_ij H J]
  exact kappa_zero_of_gap_two (rotPow k_sub_i B_ij) (rotPow k_sub_i H) (rotPow k_sub_i J) hGapRot hHrot hJrot

end Erdos168
