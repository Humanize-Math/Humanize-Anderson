import Critical.LoopRow

/-! The Fourier series of the four-dimensional periodic kernel
at every point, including at the origin. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 180000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D
local notation "X" => Coordinates 4
variable {L t : ℝ} {x : X} {k : Grid 4}
open scoped ComplexConjugate InnerProductSpace
variable [Fact (0 < L)]
local notation "Y" => PAMTorus L

theorem row_origin (ht : 0 < t) (z : Y) :
    ⟪row ht (-z), row ht (0 : Y)⟫_ℂ = (compactTorusHeat4 L (t+t) z : ℂ) := by
  rw [L2.inner_def]
  conv_rhs => rw [← compactTorusHeat4_even L (t+t) z,
      ← sub_zero (-z),← compactTorusHeat4_semigroup L ht ht,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [row_ae ht (-z),row_ae ht (0:Y)] with y hy hz
  rw [RCLike.inner_apply,hy,hz,Complex.conj_ofReal,Complex.ofReal_mul,zero_sub,
    compactTorusHeat4_even,sub_zero,mul_comm]

theorem mode_zero (k : Grid 4) :
    torusOperatorModeFn L k (0 : Y) = ((L⁻¹^2:ℝ):ℂ) := by
  simp [torusOperatorModeFn]

theorem symbol_real (L t : ℝ) (k : Grid 4) :
    torusHeatSymbol L t k = (Real.exp (-t*squareSum (periodicFrequency L k)) : ℂ) := by
  rw [torusHeatSymbol,neg_mul,Complex.ofReal_exp,Complex.ofReal_neg]

def multiplier (L t : ℝ) (k : Grid 4) := L⁻¹^4 * Real.exp (-t*squareSum (periodicFrequency L k))

theorem mode_return (ht : 0 < t) (z : Y) (k : Grid 4) :
    ⟪row ht (-z), torusOperatorFourierBasis L k⟫_ℂ *
      ⟪torusOperatorFourierBasis L k,row ht (0:Y)⟫_ℂ =
      (multiplier L (t+t) k : ℂ) * compactTorusCharacter L k z := by
  conv_lhs =>
    rhs
    rw [← inner_conj_symm]
  rw [row_mode, row_mode,show -z = 0-z by simp,torusOperatorModeFn_sub,
    mode_zero,symbol_real,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,multiplier,
    neg_add,add_mul,Real.exp_add]
  push_cast
  ring

omit [Fact (0 < L)] in
theorem heat_series (hL : 0 < L) (ht : 0 < t) (x : X) :
    HasSum (fun k : Grid 4 =>
      (multiplier L t k : ℂ) * spatialCharacter (periodicFrequency L k) x)
        (periodHeat4Real L t x : ℂ) := by
  letI : Fact (0 < L) := ⟨hL⟩
  let z := torusProjection4 L x
  have hh := (torusOperatorFourierBasis L).hasSum_inner_mul_inner
    (row (half_pos ht) (-z)) (row (half_pos ht) (0:Y))
  rw [row_origin,add_halves] at hh
  unfold z at hh
  rw [compactTorusHeat4_projection] at hh
  refine hh.congr_fun fun k => ?_
  rw [mode_return,add_halves,compactTorusCharacter_projection]

end Critical.TwoLoop.Return
