import Critical.AnnulusFrozenSilent
import Critical.TransitHeatInsert
import Critical.TransitPointSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenClippedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {x : UnitTorus} {R K : ℝ} {f : UnitTorusDomain}

theorem update_agrees (s : Gauge W φ m B A) (j : ℕ)
    (Q U : C(UnitTorus,ℝ)) (hf : Screen.Supported f (testing R x))
    (hu : ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (j+1)) → Q y = U y) :
    s.update j Q (f:H) = s.update j U (f:H) := by
  let t := s.grid.t (j+1)
  have ht := s.grid.pos (j+1)
  have hn := s.rolling_good.2.1.1
  have hσ := div_pos ht (sq_pos_of_pos hn)
  let Φ := Sync.heat ht hn
  let G (V : C(UnitTorus,ℝ)) : C(UnitTorus,ℂ) :=
    ⟨fun y => (V y:ℂ),Complex.continuous_ofReal.comp V.continuous⟩
  have hc : Confined x R (f:H) := hf.mono fun _ hy hd => hy (not_le_of_gt hd)
  have he : Screen.multiplication Q (Φ f) = Screen.multiplication U (Φ f) := by
    change torusMultiplication (G Q) (Φ f) = torusMultiplication (G U) (Φ f)
    apply Lp.ext
    filter_upwards [cut_support hσ ht hc,torusMultiplication_coe (G Q) (Φ f),
      torusMultiplication_coe (G U) (Φ f)] with y hy hq hv
    rw [hq,hv]
    by_cases hm : dist y x ≤ R+Real.sqrt t
    · change (Q y:ℂ)*_ = (U y:ℂ)*_
      rw [hu y hm]
    · have h₀ : Φ f y = 0 := hy (by
        change R+Real.sqrt t/10 < dist y x
        linarith only [not_le.mp hm,Real.sqrt_nonneg t])
      rw [h₀,mul_zero,mul_zero]
  change Screen.correction q.setup.M t Φ (Screen.multiplication Q) f =
    Screen.correction q.setup.M t Φ (Screen.multiplication U) f
  simp only [Screen.correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,he]

theorem update_near (s : Gauge W φ m B A) (j : ℕ)
    (Q : C(UnitTorus,ℝ)) (hf : Screen.Supported f (testing R x))
    (hk : 0 ≤ K) (hu : ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (j+1)) → |Q y| ≤ K) :
    ‖s.update j Q (f:H)‖ ≤ priceAt s j*K*‖(f:H)‖ := by
  let U : C(UnitTorus,ℝ) :=
    ⟨fun y => max (-K) (min K (Q y)),continuous_const.max (continuous_const.min Q.continuous)⟩
  have he (y) (hy : dist y x ≤ R+Real.sqrt (s.grid.t (j+1))) : Q y = U y := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hu y hy)
    exact (by rw [min_eq_right hb,max_eq_right ha] : Q y = max (-K) (min K (Q y)))
  rw [update_agrees s j Q U hf he]
  exact ((s.update j U).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (update_norm s j _ hk fun y => abs_le.mpr
      ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩) (norm_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary
