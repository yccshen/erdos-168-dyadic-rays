import Erdos168.AxisSeparation

/-!
# Colour Doubling Recurrence & Telescope (Dyadic Rays Step 1 & Equation (4))

Formalizes in pure `Init` (`note.md` Section 1 & 4):
1. `S_h`: subset of `Fin 3` (`S_0 = ∅`, `S_1 = {2}`, `S_2 = {2, 1}` matching `-1, -2 mod 3`).
2. `eps3 M h`: the exact all-minimizers observable `ε(x) = 1` iff every minimizer of `M`
   belongs to `S_h` (and `0` otherwise, including `h = 0` and all ties).
3. `colour_scaling_recurrence` (Equation (1) scaled by 3):
   For `M_new = rotP M_old + q * 1 + colRem h`,
     `3 * (min3 M_new - min3 M_old) - (sum3 M_new - sum3 M_old) = 3 * eps3 M_old h - h`.
4. `dyadic_telescope` (Equation (4) scaled by 3):
   Summing along `M(2^j t)` yields `3 * ∑ a_j = ∑ h_j + 3 * d(n) - 3 * d(0)`.
-/

namespace Erdos168

def sum3 (v : Vec3) : Int :=
  v.c0 + v.c1 + v.c2

/-- Scaled mean deviation `3 * d(x) = 3 * L(x) - (M_0 + M_1 + M_2)`. -/
def dev3 (v : Vec3) : Int :=
  3 * v.minCoord - sum3 v

/-- Subset `S_h = { -1 - k mod 3 : 0 ≤ k < h }` represented on `Fin 3`. -/
def S_h (h : Nat) (r : Fin 3) : Bool :=
  match h % 3 with
  | 0 => false
  | 1 => r == 2
  | _ => r == 2 || r == 1

/-- Extra units contributed by the new `u = 0` column rotated back to old colour coordinates:
    `colRemRot h r = 1` iff `r ∈ S_h`, else `0`. -/
def colRemRot (h : Nat) : Vec3 :=
  ⟨if S_h h 0 then 1 else 0,
   if S_h h 1 then 1 else 0,
   if S_h h 2 then 1 else 0⟩

/-- New `u = 0` column remainder `∑_{k=0}^{h-1} e_{-k}` before rotating back by `P^{-1}`. -/
def colRem (h : Nat) : Vec3 :=
  rotP (colRemRot h)

theorem rotP_colRemRot (h : Nat) : rotP (colRemRot h) = colRem h := rfl

/-- Observable `ε(x) = 1` iff every `r : Fin 3` attaining `minCoord M` belongs to `S_h h`. -/
def eps3 (M : Vec3) (h : Nat) : Int :=
  if (M.c0 = M.minCoord → S_h h 0 = true) ∧
     (M.c1 = M.minCoord → S_h h 1 = true) ∧
     (M.c2 = M.minCoord → S_h h 2 = true) then 1 else 0

theorem eps3_zero_or_one (M : Vec3) (h : Nat) : eps3 M h = 0 ∨ eps3 M h = 1 := by
  unfold eps3
  split <;> simp

private theorem S_h_0 (r : Fin 3) : S_h 0 r = false := by
  unfold S_h; simp

private theorem S_h_mod0 {h : Nat} (hh : h % 3 = 0) (r : Fin 3) : S_h h r = false := by
  unfold S_h; simp [hh]

private theorem S_h_mod1 {h : Nat} (hh : h % 3 = 1) :
    S_h h 0 = false ∧ S_h h 1 = false ∧ S_h h 2 = true := by
  unfold S_h; simp [hh]

private theorem S_h_mod2 {h : Nat} (hh : h % 3 = 2) :
    S_h h 0 = false ∧ S_h h 1 = true ∧ S_h h 2 = true := by
  unfold S_h; simp [hh]

theorem eps3_eq_zero_of_h0 (M : Vec3) : eps3 M 0 = 0 := by
  rcases M with ⟨c0, c1, c2⟩
  unfold eps3 Vec3.minCoord
  simp [S_h_0]
  split <;> split <;> omega

private theorem minCoord_add_const (v : Vec3) (q : Int) :
    (Vec3.add v ⟨q, q, q⟩).minCoord = v.minCoord + q := by
  rcases v with ⟨c0, c1, c2⟩
  simp [Vec3.add, Vec3.minCoord]
  repeat' split <;> omega

private theorem minCoord_rotP (v : Vec3) : (rotP v).minCoord = v.minCoord := by
  rcases v with ⟨c0, c1, c2⟩
  dsimp [rotP, Vec3.minCoord]
  split <;> split <;> split <;> omega

private theorem sum3_rotP (v : Vec3) : sum3 (rotP v) = sum3 v := by
  rcases v with ⟨c0, c1, c2⟩
  simp [sum3, rotP]
  omega

private theorem sum3_add (x y : Vec3) : sum3 (x.add y) = sum3 x + sum3 y := by
  rcases x with ⟨a0, a1, a2⟩
  rcases y with ⟨b0, b1, b2⟩
  simp [sum3, Vec3.add]
  omega

private theorem minCoord_add_colRemRot (M : Vec3) (h : Nat) :
    (M.add (colRemRot h)).minCoord = M.minCoord + eps3 M h := by
  rcases M with ⟨c0, c1, c2⟩
  have hh : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
  rcases hh with hh | hh | hh
  · have h0 := S_h_mod0 hh 0
    have h1 := S_h_mod0 hh 1
    have h2 := S_h_mod0 hh 2
    unfold Vec3.add Vec3.minCoord colRemRot eps3
    simp [Vec3.minCoord, h0, h1, h2]
    repeat' split <;> omega
  · rcases S_h_mod1 hh with ⟨h0, h1, h2⟩
    unfold Vec3.add Vec3.minCoord colRemRot eps3
    simp [Vec3.minCoord, h0, h1, h2]
    repeat' split <;> omega
  · rcases S_h_mod2 hh with ⟨h0, h1, h2⟩
    unfold Vec3.add Vec3.minCoord colRemRot eps3
    simp [Vec3.minCoord, h0, h1, h2]
    repeat' split <;> omega

private theorem sum3_colRem (h : Nat) : sum3 (colRem h) = (h % 3 : Int) := by
  have hh : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
  rcases hh with hh | hh | hh
  · have h0 := S_h_mod0 hh 0
    have h1 := S_h_mod0 hh 1
    have h2 := S_h_mod0 hh 2
    simp [colRem, rotP, sum3, colRemRot, h0, h1, h2]
    omega
  · rcases S_h_mod1 hh with ⟨h0, h1, h2⟩
    simp [colRem, rotP, sum3, colRemRot, h0, h1, h2]
    omega
  · rcases S_h_mod2 hh with ⟨h0, h1, h2⟩
    simp [colRem, rotP, sum3, colRemRot, h0, h1, h2]
    omega

/-- **Equation (1) of `note.md` (scaled by 3)**:
    If `M_new = (rotP M_old).add ⟨q, q, q⟩ |>.add (colRem h)` with `h < 3`, then
    `dev3 M_new - dev3 M_old = 3 * eps3 M_old h - (h : Int)`. -/
theorem colour_scaling_recurrence (M_old M_new : Vec3) (q : Int) (h : Nat) (hh : h < 3)
    (hrec : M_new = ((rotP M_old).add ⟨q, q, q⟩).add (colRem h)) :
    dev3 M_new - dev3 M_old = 3 * eps3 M_old h - (h : Int) := by
  subst hrec
  have heq_vec : ((rotP M_old).add ⟨q, q, q⟩).add (colRem h) =
      (rotP (M_old.add (colRemRot h))).add ⟨q, q, q⟩ := by
    rcases M_old with ⟨c0, c1, c2⟩
    simp [colRem, rotP, Vec3.add]
    exact ⟨by omega, by omega, by omega⟩
  have hmin : (((rotP M_old).add ⟨q, q, q⟩).add (colRem h)).minCoord =
      M_old.minCoord + eps3 M_old h + q := by
    rw [heq_vec, minCoord_add_const, minCoord_rotP, minCoord_add_colRemRot]
  have hsum : sum3 (((rotP M_old).add ⟨q, q, q⟩).add (colRem h)) =
      sum3 M_old + 3 * q + (h : Int) := by
    rw [sum3_add, sum3_add, sum3_rotP, sum3_colRem h]
    have hmod : (h % 3 : Int) = (h : Int) := by omega
    simp [sum3, hmod]
    omega
  unfold dev3
  rw [hmin, hsum]
  omega

/-- Finite sum helper `∑_{j=0}^{n-1} f j`. -/
def sumNat (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumNat f n + f n

/-- **Equation (4) of `note.md` (scaled by 3)**:
    Summing the doubling recurrence along a dyadic ray `M(j)` gives the exact telescope
    `3 * ∑_{j=0}^{n-1} eps3 (M j) (h j) = ∑_{j=0}^{n-1} (h j : Int) + dev3 (M n) - dev3 (M 0)`. -/
theorem dyadic_telescope (M : Nat → Vec3) (q : Nat → Int) (h : Nat → Nat)
    (hh : ∀ j, h j < 3)
    (hstep : ∀ j, M (j + 1) = ((rotP (M j)).add ⟨q j, q j, q j⟩).add (colRem (h j)))
    (n : Nat) :
    3 * sumNat (fun j => eps3 (M j) (h j)) n =
      sumNat (fun j => (h j : Int)) n + dev3 (M n) - dev3 (M 0) := by
  induction n with
  | zero =>
    simp [sumNat]
  | succ n ih =>
    rw [sumNat, sumNat, Int.mul_add]
    have hrec := colour_scaling_recurrence (M n) (M (n + 1)) (q n) (h n) (hh n) (hstep n)
    omega

end Erdos168
