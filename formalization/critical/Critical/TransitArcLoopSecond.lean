import Critical.TransitArcLoopQuartic
import Critical.TransitArcLoopLines


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcLoopSecondInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 512
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
local notation "χ" => compactTorusCharacter 1
variable {U : Tap → Slot Ω} {V : Channels Ω} {C s : ℝ}


variable {D g H : ℝ}




open TwoLoop.Return.Difference.Fourth

theorem second_mode (x : UnitTorus) (k : I) (hk : frequency k ≤ 128) :
    ‖χ k x + χ (-k) x - 2*χ 0 x‖ ≤ 2048*dist x 0^2 := by
  have he : χ k x * χ (-k) x = 1 := by
    rw [← compactTorusCharacter_add_modes,add_neg_cancel,char_zero]
  have hc : χ k x + χ (-k) x - 2*χ 0 x = -((χ k x-1)*(χ (-k) x-1)) := by
    rw [sub_mul,mul_sub,he,char_zero]
    ring
  rw [hc,norm_neg,norm_mul]
  have h := mul_le_mul (character_cost k x) (character_cost (-k) x) (norm_nonneg _)
    ((norm_nonneg _).trans (character_cost k x))
  rw [cost_neg,← sq,mul_pow] at h
  have hh : TwoLoop.Return.Difference.Fourth.cost k ^ 2 ≤ 2048 := by
    have hh := pow_le_pow_left₀ (cost_nonneg k) (cost_le k) 2
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ frequency k from squareSum_nonneg _)] at hh
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

theorem second_duo [IsFiniteMeasure μ] (h : Line μ U) (hs : 0 < s) {k : I}
    (hk : frequency k ≤ 128) (l : I) :
    ‖angular (fun i => Feed.marked μ (bands U) i l) k‖ ≤ 2048*charge₂ μ U s := by
  let c (z : Ends × Ends) := duo μ U U z * χ l (z.2.1-z.1.2)
  let q (z : Ends × Ends) := z.1.1-z.2.2
  have hq : Continuous q := continuous_fst.fst.sub continuous_snd.snd
  have hy : Continuous c := (continuous_duo h h).mul
    ((char_cont l).comp (continuous_snd.fst.sub continuous_fst.snd))
  have hw : Continuous (fun z => charWeight s (q z)) := by unfold charWeight;fun_prop
  let f (i : I) (z : Ends × Ends) := c z * χ i (q z)
  have hi (i : I) : Integrable (f i) (π₄) :=
    (hy.mul ((char_cont i).comp hq)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (i : I) : Feed.marked μ (bands U) i l = ∫ z, f i z ∂(π₄) := by
    rw [Feed.marked,line_duo h h]
    apply integral_congr_ae
    filter_upwards with z
    rw [← mul_assoc,phase_cross]
    unfold f c q
    ring
  have hsum : Integrable (fun z => f k z + f (-k) z) (π₄) := (hi k).add (hi (-k))
  have hz : Integrable (fun z => 2 * f 0 z) (π₄) := (hi 0).const_mul (2:ℂ)
  simp only [angular,he]
  rw [← integral_add (hi k) (hi (-k)),← integral_const_mul,
    ← integral_sub hsum hz,charge₂,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (hsum.sub hz).norm
    ((continuous_const.mul (hw.mul (continuous_duo h h).norm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_)
  intro z
  change ‖f k z + f (-k) z - 2*f 0 z‖ ≤ 2048*(charWeight s (q z)*‖duo μ U U z‖)
  rw [show f k z + f (-k) z - 2*f 0 z =
      (χ k (q z) + χ (-k) (q z) - 2*χ 0 (q z))*c z by unfold f;ring,
    norm_mul,show ‖c z‖ = ‖duo μ U U z‖ by unfold c;rw [norm_mul,compactTorusCharacter_norm,mul_one],
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((second_mode _ k hk).trans
    (mul_le_mul_of_nonneg_left (char_weight hs _).2.1 (by norm_num))) (norm_nonneg _)

end Warm
end Critical.Tangent.Cubic
