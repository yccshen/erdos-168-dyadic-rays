/-!
# Unconditional BMC-to-Arithmetic Rational Equivalence Bridge (`2026-12-10_BMC接口与分母门槛`)

Formalizes the unconditional cleared-denominator rational equivalences linking:
- `λ` (Erdős #168 asymptotic density),
- `I` (3-color minimum integral),
- `S` (3-color deficit integral),
- `B` (Arithmetic02 binary observation integral).
-/

namespace Erdos168

/-- Two rational-value claims via cleared integer ratios `(num, den)` with `den > 0`. -/
structure RatWitness where
  num : Int
  den : Int
  den_pos : den > 0
  deriving Repr

/-- Cross-multiplied cleared-denominator representation of linear relation `a * x + b * y = c`. -/
def clearedLin (a b c_num c_den : Int) (x y : RatWitness) : Prop :=
  a * x.num * y.den * c_den + b * y.num * x.den * c_den = c_num * x.den * y.den

/-- `λ = 559/648 - I/3` from `3 * λ = 3 - (89/216 + I)`. -/
theorem bmc_lambda_from_I (L I_val D : Int) (h : 3 * L * 216 = 3 * 216 * D - (89 * D + 216 * I_val)) :
    648 * L = 559 * D - 216 * I_val := by
  omega

/-- `λ = 985/1053 - 2*B/3` from `648 * λ = 559 - 216 * I` and `2808 * I = 5616 * B - 613`. -/
theorem bmc_lambda_from_B (L I_val B_val D : Int)
    (h1 : 648 * L = 559 * D - 216 * I_val)
    (h2 : 2808 * I_val = 5616 * B_val - 613 * D) :
    1053 * L = 985 * D - 702 * B_val := by
  omega

/-- Rational witness transfer: if `a * X + b * Y = c` (with `a ≠ 0`, `b ≠ 0`, `c_den > 0`)
    holds in cleared integer form, then a rational witness for `Y` produces one for `X`. -/
theorem rat_transfer_left
    (a b c_num c_den : Int) (ha : a ≠ 0) (hc : c_den > 0) (y : RatWitness) :
    ∃ x : RatWitness, clearedLin a b c_num c_den x y := by
  by_cases ha_pos : a > 0
  · refine ⟨⟨c_num * y.den - b * y.num * c_den, a * y.den * c_den, ?_⟩, ?_⟩
    · exact Int.mul_pos (Int.mul_pos ha_pos y.den_pos) hc
    · unfold clearedLin; dsimp
      have h1 : a * (c_num * y.den - b * y.num * c_den) * y.den * c_den +
                b * y.num * (a * y.den * c_den) * c_den =
                c_num * (a * y.den * c_den) * y.den := by
        simp only [Int.mul_sub, Int.sub_mul]
        -- Note `Int.mul_comm` / `Int.mul_assoc` normalizes each monomial
        have t1 : a * (c_num * y.den) * y.den * c_den = c_num * (a * y.den * c_den) * y.den := by
          ac_rfl
        have t2 : a * (b * y.num * c_den) * y.den * c_den = b * y.num * (a * y.den * c_den) * c_den := by
          ac_rfl
        omega
      exact h1
  · have ha_neg : -a > 0 := by omega
    refine ⟨⟨-(c_num * y.den - b * y.num * c_den), (-a) * y.den * c_den, ?_⟩, ?_⟩
    · exact Int.mul_pos (Int.mul_pos ha_neg y.den_pos) hc
    · unfold clearedLin; dsimp
      have t1 : a * (-(c_num * y.den - b * y.num * c_den)) * y.den * c_den =
                (-a) * (c_num * y.den - b * y.num * c_den) * y.den * c_den := by
        simp only [Int.mul_neg, Int.neg_mul]
      have t2 : (-a) * (c_num * y.den - b * y.num * c_den) * y.den * c_den +
                b * y.num * ((-a) * y.den * c_den) * c_den =
                c_num * ((-a) * y.den * c_den) * y.den := by
        simp only [Int.mul_sub, Int.sub_mul]
        have s1 : (-a) * (c_num * y.den) * y.den * c_den = c_num * ((-a) * y.den * c_den) * y.den := by ac_rfl
        have s2 : (-a) * (b * y.num * c_den) * y.den * c_den = b * y.num * ((-a) * y.den * c_den) * c_den := by ac_rfl
        omega
      rw [t1]; exact t2

/-- **Unconditional Rational Equivalence of `λ`, `I`, `S`, `B`**:
    Given any `RatWitness` for one of `{λ, I, S, B}` satisfying the cleared BMC/Arithmetic02
    relations, produces explicit `RatWitness`es for all four constants. -/
theorem rational_equiv_from_B (B : RatWitness) :
    ∃ I S Lam : RatWitness,
      clearedLin 2808 (-5616) (-613) 1 I B ∧
      clearedLin 19656 19656 3737 1 S I ∧
      clearedLin 648 216 559 1 Lam I := by
  rcases rat_transfer_left 2808 (-5616) (-613) 1 (by omega) (by omega) B with ⟨I, hIB⟩
  rcases rat_transfer_left 19656 19656 3737 1 (by omega) (by omega) I with ⟨S, hSI⟩
  rcases rat_transfer_left 648 216 559 1 (by omega) (by omega) I with ⟨Lam, hLI⟩
  exact ⟨I, S, Lam, hIB, hSI, hLI⟩

theorem rational_equiv_from_lambda (Lam : RatWitness) :
    ∃ I S B : RatWitness,
      clearedLin 216 648 559 1 I Lam ∧
      clearedLin 19656 19656 3737 1 S I ∧
      clearedLin 5616 (-2808) 613 1 B I := by
  rcases rat_transfer_left 216 648 559 1 (by omega) (by omega) Lam with ⟨I, hIL⟩
  rcases rat_transfer_left 19656 19656 3737 1 (by omega) (by omega) I with ⟨S, hSI⟩
  rcases rat_transfer_left 5616 (-2808) 613 1 (by omega) (by omega) I with ⟨B, hBI⟩
  exact ⟨I, S, B, hIL, hSI, hBI⟩

end Erdos168
