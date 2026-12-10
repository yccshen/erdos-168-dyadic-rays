/-!
# Signed Exchange Coefficients (Ledger A07, A10 Lemma 2)

Formalizes 3-color background vectors `Vec3`, the signed exchange coefficient
`kappa C H J = min(C + H) + min(C + J) - min(C) - min(C + H + J)`,
and proves:
1. `-1 ≤ kappa C H J ≤ 1` for all `H, J ∈ {0, 1}^3`.
2. `kappa C H J = 0` whenever one coordinate of `C` is at least `2` below both competitors.
-/

namespace Erdos168

structure Vec3 where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving Repr, DecidableEq

def Vec3.add (x y : Vec3) : Vec3 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

def Vec3.minCoord (x : Vec3) : Int :=
  if x.c0 ≤ x.c1 then
    (if x.c0 ≤ x.c2 then x.c0 else x.c2)
  else
    (if x.c1 ≤ x.c2 then x.c1 else x.c2)

def isZeroOne (v : Vec3) : Prop :=
  (v.c0 = 0 ∨ v.c0 = 1) ∧ (v.c1 = 0 ∨ v.c1 = 1) ∧ (v.c2 = 0 ∨ v.c2 = 1)

def kappa (C H J : Vec3) : Int :=
  (C.add H).minCoord + (C.add J).minCoord - C.minCoord - ((C.add H).add J).minCoord

def hasGapTwoMin (C : Vec3) : Prop :=
  (C.c0 + 2 ≤ C.c1 ∧ C.c0 + 2 ≤ C.c2) ∨
  (C.c1 + 2 ≤ C.c0 ∧ C.c1 + 2 ≤ C.c2) ∨
  (C.c2 + 2 ≤ C.c0 ∧ C.c2 + 2 ≤ C.c1)

theorem minCoord_add_zeroOne (C V : Vec3) (hV : isZeroOne V) :
    C.minCoord ≤ (C.add V).minCoord ∧ (C.add V).minCoord ≤ C.minCoord + 1 := by
  unfold Vec3.minCoord Vec3.add isZeroOne at *
  dsimp at *
  split <;> split <;> split <;> split <;> omega

/-- Ledger A07: Every `{0, 1}^3` exchange coefficient lies in `{-1, 0, 1}`. -/
theorem kappa_bounds (C H J : Vec3) (hH : isZeroOne H) (hJ : isZeroOne J) :
    -1 ≤ kappa C H J ∧ kappa C H J ≤ 1 := by
  have h1 := minCoord_add_zeroOne C H hH
  have h2 := minCoord_add_zeroOne (C.add J) H hH
  have hcomm : (C.add H).add J = (C.add J).add H := by
    cases C; cases H; cases J
    simp [Vec3.add]
    exact ⟨by omega, by omega, by omega⟩
  unfold kappa
  rw [hcomm]
  omega

private theorem minCoord_add_of_c0_gap (C H : Vec3)
    (h0 : C.c0 + 2 ≤ C.c1 ∧ C.c0 + 2 ≤ C.c2)
    (hH : (0 ≤ H.c0 ∧ H.c0 ≤ 2) ∧ (0 ≤ H.c1 ∧ H.c1 ≤ 2) ∧ (0 ≤ H.c2 ∧ H.c2 ≤ 2)) :
    (C.add H).minCoord = C.c0 + H.c0 := by
  unfold Vec3.minCoord Vec3.add
  dsimp
  split <;> split <;> omega

private theorem minCoord_add_of_c1_gap (C H : Vec3)
    (h1 : C.c1 + 2 ≤ C.c0 ∧ C.c1 + 2 ≤ C.c2)
    (hH : (0 ≤ H.c0 ∧ H.c0 ≤ 2) ∧ (0 ≤ H.c1 ∧ H.c1 ≤ 2) ∧ (0 ≤ H.c2 ∧ H.c2 ≤ 2)) :
    (C.add H).minCoord = C.c1 + H.c1 := by
  unfold Vec3.minCoord Vec3.add
  dsimp
  split <;> split <;> omega

private theorem minCoord_add_of_c2_gap (C H : Vec3)
    (h2 : C.c2 + 2 ≤ C.c0 ∧ C.c2 + 2 ≤ C.c1)
    (hH : (0 ≤ H.c0 ∧ H.c0 ≤ 2) ∧ (0 ≤ H.c1 ∧ H.c1 ≤ 2) ∧ (0 ≤ H.c2 ∧ H.c2 ≤ 2)) :
    (C.add H).minCoord = C.c2 + H.c2 := by
  unfold Vec3.minCoord Vec3.add
  dsimp
  split <;> split <;> omega

private theorem isZeroOne_in01 (V : Vec3) (hV : isZeroOne V) :
    (0 ≤ V.c0 ∧ V.c0 ≤ 1) ∧ (0 ≤ V.c1 ∧ V.c1 ≤ 1) ∧ (0 ≤ V.c2 ∧ V.c2 ≤ 1) := by
  unfold isZeroOne at hV
  omega

/-- Ledger A10 Lemma 2: A unique minimum with gap ≥ 2 forces `kappa = 0`. -/
theorem kappa_zero_of_gap_two (C H J : Vec3)
    (hGap : hasGapTwoMin C) (hH : isZeroOne H) (hJ : isZeroOne J) :
    kappa C H J = 0 := by
  have hH01 := isZeroOne_in01 H hH
  have hJ01 := isZeroOne_in01 J hJ
  have hH02 : (0 ≤ H.c0 ∧ H.c0 ≤ 2) ∧ (0 ≤ H.c1 ∧ H.c1 ≤ 2) ∧ (0 ≤ H.c2 ∧ H.c2 ≤ 2) := by omega
  have hJ02 : (0 ≤ J.c0 ∧ J.c0 ≤ 2) ∧ (0 ≤ J.c1 ∧ J.c1 ≤ 2) ∧ (0 ≤ J.c2 ∧ J.c2 ≤ 2) := by omega
  have hHJ02 : (0 ≤ (H.add J).c0 ∧ (H.add J).c0 ≤ 2) ∧
               (0 ≤ (H.add J).c1 ∧ (H.add J).c1 ≤ 2) ∧
               (0 ≤ (H.add J).c2 ∧ (H.add J).c2 ≤ 2) := by
    dsimp [Vec3.add]; omega
  have hZ02 : (0 ≤ (0 : Int) ∧ (0 : Int) ≤ 2) ∧ (0 ≤ (0 : Int) ∧ (0 : Int) ≤ 2) ∧ (0 ≤ (0 : Int) ∧ (0 : Int) ≤ 2) := by omega
  have h0eq : C.add ⟨0, 0, 0⟩ = C := by cases C; simp [Vec3.add]
  have hassoc : (C.add H).add J = C.add (H.add J) := by
    cases C; cases H; cases J
    simp [Vec3.add]
    exact ⟨by omega, by omega, by omega⟩
  unfold kappa
  rw [hassoc]
  rcases hGap with h0 | h1 | h2
  · have eC : C.minCoord = C.c0 := by
      have := minCoord_add_of_c0_gap C ⟨0, 0, 0⟩ h0 hZ02
      rw [h0eq] at this; dsimp at this; omega
    have eH := minCoord_add_of_c0_gap C H h0 hH02
    have eJ := minCoord_add_of_c0_gap C J h0 hJ02
    have eHJ := minCoord_add_of_c0_gap C (H.add J) h0 hHJ02
    dsimp [Vec3.add] at eH eJ eHJ ⊢
    omega
  · have eC : C.minCoord = C.c1 := by
      have := minCoord_add_of_c1_gap C ⟨0, 0, 0⟩ h1 hZ02
      rw [h0eq] at this; dsimp at this; omega
    have eH := minCoord_add_of_c1_gap C H h1 hH02
    have eJ := minCoord_add_of_c1_gap C J h1 hJ02
    have eHJ := minCoord_add_of_c1_gap C (H.add J) h1 hHJ02
    dsimp [Vec3.add] at eH eJ eHJ ⊢
    omega
  · have eC : C.minCoord = C.c2 := by
      have := minCoord_add_of_c2_gap C ⟨0, 0, 0⟩ h2 hZ02
      rw [h0eq] at this; dsimp at this; omega
    have eH := minCoord_add_of_c2_gap C H h2 hH02
    have eJ := minCoord_add_of_c2_gap C J h2 hJ02
    have eHJ := minCoord_add_of_c2_gap C (H.add J) h2 hHJ02
    dsimp [Vec3.add] at eH eJ eHJ ⊢
    omega

end Erdos168
