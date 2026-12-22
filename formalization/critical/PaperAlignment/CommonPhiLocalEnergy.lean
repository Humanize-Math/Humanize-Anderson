import PaperAlignment.CommonPhiLocalChoice

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace LocalSeed

variable {G : KineticMatrix} {t : ℝ} {S : Set UnitTorus}

theorem cutoff_point (i : Cutoff) (x : UnitTorus) (Y : FieldSample) {D : ℝ}
    (hy : |coupling i.strength i.ε * (Y x).re| ≤ D/i.ε^2) :
    clampedPotential D i.strength i.ε Y x = rawPotential i.strength i.ε Y x := by
  rw [abs_le] at hy
  simp only [clampedPotential,ContinuousMap.coe_mk,rawPotential,neg_div,min_eq_right hy.2,
    max_eq_right hy.1]

theorem local_operator (i : Cutoff) (Y : FieldSample) (c : ℝ) {B D : ℝ} (hb : D ≤ B)
    (hy : ∀ x ∈ S, |coupling i.strength i.ε * (Y x).re| ≤ D/i.ε^2)
    (v : UnitTorusDomain) (hv : Screen.Supported v S) :
    initialEffectivePotential B i.strength i.ε c Y v =
      initialEffectivePotential D i.strength i.ε c Y v := by
  apply Lp.ext
  unfold initialEffectivePotential
  filter_upwards [torusMultiplication_coe (clampedPotential B i.strength i.ε Y -
    ContinuousMap.const UnitTorus (c:ℂ)) v,torusMultiplication_coe (clampedPotential D i.strength i.ε Y -
    ContinuousMap.const UnitTorus (c:ℂ)) v,hv] with x hx hx' hs
  rw [hx,hx']
  by_cases h : x ∈ S
  · have hd := hy x h
    have hu := hd.trans (div_le_div_of_nonneg_right hb (sq_nonneg _))
    simp only [ContinuousMap.sub_apply,cutoff_point i x Y hd,cutoff_point i x Y hu]
  rw [hs h,mul_zero,mul_zero]

theorem local_gap {Z : Type} [MeasurableSpace Z] (ht : 0 < t) (b : Sample Z)
    (u : Z) (hp : Principal b.ref) (hG : matrixCube G (1/8))
    {X : UnitTorusOperator} (hv : t*‖X‖ ≤ 1/4)
    (hx : ∀ v, Screen.Supported v S → Micro.price X v ≤ Micro.price (b.V u) v) :
    CoerciveOn (matrixHeat G hG) (b.A u) t (1/4) S := by
  intro v hs
  have ha := hx v hs
  unfold Micro.price at ha
  have hh : ‖X‖ ≤ (1/4)/t := (le_div_iff₀ ht).mpr ((mul_comm _ _).trans_le hv)
  have he : |(⟪X v,(v:UnitTorusL2)⟫_ℂ).re| ≤ ‖X‖*‖(v:UnitTorusL2)‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((X).le_opNorm _) (norm_nonneg _)
  have hu : ∀ j, (matrixHeat G hG).ω j ≤ 3/2*massiveFrequency 1 j := hG.upper
  rw [Screen.level,Screen.mass,Screen.form,Sample.apply,inner_add_left,Complex.add_re]
  linarith only [Screen.initial_free ht hu v,hp v,(abs_le.mp he).1,ha,
    mul_le_mul_of_nonneg_right hh (sq_nonneg ‖(v:UnitTorusL2)‖),
    show (1/2)/t*‖(v:UnitTorusL2)‖^2 = 2*((1/4)/t*‖(v:UnitTorusL2)‖^2) by ring]

end LocalSeed
end PhiPlane
end Critical.Shield.Prescribed
