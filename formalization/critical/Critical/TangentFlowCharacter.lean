import Critical.TangentFlowStencilBoard


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowCharacterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

local notation "χ" => compactTorusCharacter 1

/-! Estimate each Fourier character before integration against the
anchored measure. No reflection property of the measure is needed. -/

def charRow (x : UnitTorus) (c : ℂ) (k : I) := (c * χ k x).re

theorem char_zero (x : UnitTorus) : χ 0 x = 1 := by
  simp [character,torusOperatorModeFn]

theorem char_fourth (ds : List I) (x : UnitTorus) (c : ℂ) (k : I) :
    |iter ds (charRow x c) k| ≤ ‖c‖ * dist x 0 ^ ds.length * tariff ds := by
  induction ds generalizing c with
  | nil =>
    simp only [iter,List.length_nil,pow_zero,mul_one,tariff,List.map_nil,List.prod_nil]
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul,compactTorusCharacter_norm,mul_one]
  | cons d ds ih =>
    rw [iter,show diff d (charRow x c) = charRow x (c*(χ d x - 1)) by
      funext l
      rw [diff,charRow,charRow,charRow,compactTorusCharacter_add_modes,← Complex.sub_re]
      congr 1
      ring]
    refine (ih _).trans ?_
    rw [norm_mul,List.length_cons,pow_succ,
      show tariff (d::ds) = TwoLoop.Return.Difference.Fourth.cost d * tariff ds from rfl]
    have hn := tariff_nonneg ds
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (character_cost d x)
        (norm_nonneg c)) (by positivity)) hn).trans_eq (by ring)

theorem char_second (x : UnitTorus) (c : ℂ) (k : I) (hk : frequency k ≤ 128) :
    |2*charRow x c 0 - charRow x c k - charRow x c (-k)| ≤ 2048*‖c‖*dist x 0^2 := by
  have he : χ k x * χ (-k) x = 1 := by
    rw [← compactTorusCharacter_add_modes,add_neg_cancel,char_zero]
  have hc : 2*charRow x c 0 - charRow x c k - charRow x c (-k) =
      (c*((χ k x-1)*(χ (-k) x-1))).re := by
    rw [show (χ k x-1)*(χ (-k) x-1) = 2-χ k x-χ (-k) x by
      rw [sub_mul,mul_sub,he];ring]
    simp [charRow,char_zero,mul_sub]
    ring
  rw [hc]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul]
  have h := mul_le_mul (character_cost k x) (character_cost (-k) x) (norm_nonneg _)
    ((norm_nonneg _).trans (character_cost k x))
  rw [cost_neg,← sq,mul_pow] at h
  have hh : TwoLoop.Return.Difference.Fourth.cost k ^ 2 ≤ 2048 := by
    have hh := pow_le_pow_left₀ (cost_nonneg k) (cost_le k) 2
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ frequency k from squareSum_nonneg _)] at hh
    linarith
  exact (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _))) (norm_nonneg c)).trans_eq (by ring)

end Critical.Tangent.Cubic
