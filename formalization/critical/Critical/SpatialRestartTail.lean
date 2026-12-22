import Critical.SpatialRestartCut

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance spatialRestartTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 120000
open Collar Shot VaryMatrix

variable {x : UnitTorus} {R r : ℝ} {D : UnitTorusOperator}
local notation "H" => UnitTorusL2
local notation "Y" => UnitTorusDomain


variable {w κ : ℝ} {y : UnitTorus}

theorem cutoff_tail (hr : 0 < r) (ht : r ≤ 1) {k : ℝ}
    (p : Layout (Profile.radius x r) k) (u : Y)
    (hy : dist x y ≤ r/16) (hw : 0 < w) (h₁ : w ≤ 1) (hk : 0 ≤ κ) :
    ‖(u:H) - (p.τ.cut u:H)‖ ≤ Real.exp (-(κ/w*(r/24))) *
      ‖Decay.weight (-Decay.radial y w κ) (u:H)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [p.τ.remainder u,torusMultiplication_coe
    (unitTorusExponentialWeight (-Decay.radial y w κ)) (u:H)] with b hb he
  rw [Submodule.coe_sub] at hb
  rw [hb,Decay.weight,he,norm_mul,norm_mul]
  change ‖1-(p.τ.θ b:ℂ)‖ * _ ≤ _ *
    (‖(Real.exp (-Decay.radial y w κ b):ℂ)‖ * ‖(u:H) b‖)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,←mul_assoc,
    ←Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hn : 2*Real.pi*dist b x < r
  · rw [p.full b ((Profile.near x hr ht b hn).trans (by norm_num : (1:ℝ) < 7)),
      Complex.ofReal_one,sub_self,norm_zero]
    exact (Real.exp_pos _).le
  have hd : r/8 ≤ dist b x := by
    linarith only [le_of_not_gt hn,mul_le_mul_of_nonneg_right Real.pi_le_four (show 0 ≤ dist b x from dist_nonneg)]
  have hf : r/16 ≤ dist b y := by
    have := dist_triangle b y x
    rw [dist_comm y x] at this
    linarith only [hd,hy,this]
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (p.τ.interval b).2)]
  refine (sub_le_self _ (p.τ.interval b).1).trans (Real.one_le_exp_iff.mpr ?_)
  rw [Decay.radial,ContinuousMap.neg_apply,neg_neg,add_comm,← sub_eq_add_neg,sub_nonneg]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hf] : r/24 ≤ 2*dist b y/3)
    (div_nonneg hk hw.le)).trans (screeningDistanceWeight_bounds y b hw h₁ hk).1

end Critical.Shield.Method.Vary.Gauge.Room
