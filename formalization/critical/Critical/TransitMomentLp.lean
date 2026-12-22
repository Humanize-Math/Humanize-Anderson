import Critical.TransitMomentBound
import FixedMass.CumulantRarePerturbation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentLpInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
namespace Gauge.Strip
open Alarm.OffBall
open scoped MeasureTheory ProbabilityTheory

theorem moment_of_rare {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {A : ℝ} (ha : 2 ≤ A) (X : Z → ℝ) (hm : Measurable X)
    (hb : ∀ z, |X z| ≤ Real.exp (2*A))
    (hr : μ.real {z | A^26 < |X z|} ≤ 4*Real.exp (-(64*A))) :
    eLpNorm (fun z => |X z|) 16 μ ≤ ENNReal.ofReal (A^27) := by
  let E := {z | A^26 < |X z|}
  have he : MeasurableSet E := measurableSet_lt measurable_const hm.abs
  have hp : μ E ≤ ENNReal.ofReal (Real.exp (-48*A)) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (hr.trans ?_)
    have h₀ : 4 ≤ Real.exp (16*A) := by linarith only [ha,Real.add_one_le_exp (16*A)]
    exact (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add];congr 1;ring)
  have hy := eLpNorm_le_of_small_exception (X := fun z => (X z:ℂ)) he
    (Real.exp_pos _).le (show 0 ≤ A^26 by positivity) (Real.exp_pos _).le hp
    (by decide : (0:ℕ) < 16)
    (Filter.Eventually.of_forall fun z => by rw [Complex.norm_real,Real.norm_eq_abs];exact hb z)
    (Filter.Eventually.of_forall fun z hz => by
      rw [Complex.norm_real,Real.norm_eq_abs];exact le_of_not_gt hz)
  have hh : eLpNorm (fun z => |X z|) 16 μ ≤ eLpNorm (fun z => (X z:ℂ)) 16 μ := by
    exact eLpNorm_mono_ae (Filter.Eventually.of_forall fun z => by
      rw [Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs])
  norm_num only [Nat.cast_ofNat] at hy
  refine hh.trans (hy.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [← Real.exp_mul,← Real.exp_add]
  have hx : Real.exp (2*A + -48*A*(1/16)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [ha])
  linarith only [hx,one_le_pow₀ (n:=26) (by linarith only [ha] : 1 ≤ A),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ A^26)]
end Gauge.Strip
end Critical.Shield.Method.Vary
