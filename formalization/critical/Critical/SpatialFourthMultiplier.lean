import Critical.SpatialFourthBlock
import Critical.SpatialFourthSeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthMultiplierInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}

def extendField (Q : C(UnitTorus,ℝ)) : C(UnitTorus,ℂ) := ⟨fun y => (Q y:ℂ), by fun_prop⟩
def perturbing (Q : C(UnitTorus,ℝ)) := torusMultiplication (extendField Q)

theorem cut_seed (hj : j < s.grid.k) (hp : RateProbes s K)
    (Q : C(UnitTorus,ℝ)) (z : ℕ → Ω) (x : UnitTorus) :
    h.frozenVectorRate j z 0 (perturbing Q) x =
      h.frozenVectorRate j z 0 (perturbing (Spatial.Gate.cut x (range₀) (r₁) Q)) x := by
  let L := h.frozenLinear hj hp z x
  let U := Spatial.Gate.cut x (range₀) (r₁) Q
  have hm : Muted (perturbing Q - perturbing U) x (range₀) := by
    intro f hf
    have he : perturbing Q (f:UnitTorusL2) = perturbing U (f:UnitTorusL2) := by
      apply Lp.ext
      unfold perturbing
      filter_upwards [hf, torusMultiplication_coe (extendField Q) (f:UnitTorusL2),
        torusMultiplication_coe (extendField U) (f:UnitTorusL2)] with y hy h₁ h₂
      rw [h₁,h₂]
      by_cases hr : dist y x ≤ (range₀)
      · have hb : U y = Q y := cut_near Q (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
          (hr.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
        simp only [extendField,ContinuousMap.coe_mk,hb]
      · rw [hy hr,mul_zero,mul_zero]
    rw [ContinuousLinearMap.sub_apply,he,sub_self,inner_zero_left]
  change L (perturbing Q) = L (perturbing U)
  rw [← sub_eq_zero,← map_sub]
  exact h.muted_vector hj z hm

theorem perturbing_norm (x : UnitTorus) (R v : ℝ) (Q : C(UnitTorus,ℝ)) :
    ‖perturbing (Spatial.Gate.cut x R v Q)‖ ≤ ‖Q‖ := by
  refine (torusMultiplication_norm_le _).trans ((ContinuousMap.norm_le _ (norm_nonneg Q)).mpr ?_)
  intro y
  change ‖(Spatial.Gate.cut x R v Q y : ℂ)‖ ≤ ‖Q‖
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (cut_size x _ _ Q y).trans (by simpa only [Real.norm_eq_abs] using Q.norm_coe_le_norm y)

theorem cut_l2 (x : UnitTorus) (R : ℝ) {v : ℝ} (hv : 0 < v) (Q : C(UnitTorus,ℝ)) :
    (∫ y, ‖extendField (Spatial.Gate.cut x R v Q) y‖^2 ∂μ) ≤
      Spatial.Gate.mass x R v Q ^2 := by
  let E := Spatial.Gate.region x R v
  have hE : MeasurableSet E := measurableSet_closedBall
  have hi : Integrable (fun y => (Q y)^2) μ :=
    (Q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc := (extendField (Spatial.Gate.cut x R v Q)).continuous.norm.pow 2
  rw [Spatial.Gate.mass,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    ← integral_indicator hE]
  refine integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hi.indicator hE) ?_
  intro y
  change ‖(Spatial.Gate.cut x R v Q y : ℂ)‖^2 ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  by_cases hy : y ∈ E
  · rw [Set.indicator_of_mem hy,← sq_abs (Q y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (cut_size _ _ _ _ _) 2
  · rw [Set.indicator_of_not_mem hy,cut_far Q hv hy,abs_zero,zero_pow (by decide : 2 ≠ 0)]

end Room
end Gauge
end Critical.Shield.Method.Vary
