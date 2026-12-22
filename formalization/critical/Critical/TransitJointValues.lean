import Critical.TransitJointSelect
import Critical.TransitJointAligned

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitJointValueInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A : ℝ}



variable {q φ W d B s m} {p z : ℕ → Record.Box} {j : ℕ}

theorem dual_readings (hσ : 0 < q.massRate)
    (hε : Real.exp (-(8*(2*q.massRate))*scale j) ≤ 1/2)
    (h : ∃ x, q.JointChoice φ W d B s m J A j (p (j+1)) (z (j+1)) x)
    (hp : q.LowError φ W d B s m p j) (hz : q.LowError φ W d B s m z j) :
    let a₀ := q.dualAlign φ W d B s m J A
    let x := a₀ (j+1) (p (j+1)) (z (j+1))
    let r := q.point (j+1) (z (j+1))
    let V := Seed.copy W 0
    q.IntervalTest φ W d B s m J A a₀ p z (j+1) j j ∧
    (∀ i, j ≤ i → i ≤ j+1 → q.IntervalTest φ W d B s m J A a₀ p z (j+1) (j+1) i) ∧
    ∀ hx : |x| ≤ q.L*Real.exp (2*scale (j+1)),
      let a : Record.Point (scale (j+1)) q.L := { r with c := x, mass := hx }
      RealAxis.Resets φ V ((q.point (j+1) (p (j+1))).law φ V) (a.law φ V)
        (scale (j+1)) (Seed.View.D s.half) (q.jointRate d) := by
  intro a₀ x r V
  obtain ⟨hx,hr,hu,hl,hupper,hlower⟩ := dualAlign_spec h
  have he (i) (hi : i ≤ j+1) : Real.exp (-(8*(2*q.massRate))*scale (j+1)) ≤
      Real.exp (-(8*(2*q.massRate))*scale i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (scale_mono hi) (by linarith only [hσ]))
  have hsmall : Real.exp (-(8*(2*q.massRate))*scale (j+1)) ≤
      Real.exp (-(8*(2*q.massRate))*scale j)*(1/2) := by
    rw [scale_succ,← mul_assoc,mul_two,Real.exp_add]
    exact mul_le_mul_of_nonneg_left hε (Real.exp_pos _).le
  refine ⟨⟨hx,hl,?_,?_⟩,?_,fun _ => hr⟩
  · exact (abs_sub_le _ _ _).trans ((add_le_add hp hlower).trans
      (by linarith only [hsmall,Real.exp_pos (-(8*(2*q.massRate))*scale j)]))
  · exact hz.trans (div_le_self (Real.exp_pos _).le (by norm_num))
  intro i _ hi
  refine ⟨hx,hu,?_,?_⟩
  · rw [abs_sub_comm]
    exact hupper.trans (he i hi)
  change |q.localMean φ W d B s m (j+1) (z (j+1)) -
    q.localMean φ W d B s m (j+1) (z (j+1))| ≤ _
  rw [sub_self,abs_zero]
  exact (Real.exp_pos _).le

end Critical.Trajectory.Chart
