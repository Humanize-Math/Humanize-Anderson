import Critical.ClockCutTable
import Critical.ClockModeLeg

/-! Integrating the two heat legs at the actual logarithmic radius. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 610000


namespace FourPoint
open Quadrature


private theorem table_deriv {L P R S : ℝ → ℝ} {l p r s t : ℝ}
    (hL : HasDerivAt L (2*l-2*L t) t) (hP : HasDerivAt P (2*p-2*P t) t)
    (hR : HasDerivAt R (2*r-2*R t) t) (hS : HasDerivAt S (2*s-2*S t) t) :
    HasDerivAt (fun u => table (L u) (P u) (R u) (S u))
      (2*slope 1 (L t) (P t) (R t) (S t) 1 l p r s - 4*table (L t) (P t) (R t) (S t)) t := by
  have a := ((((hL.const_mul 20).const_add 10).add (hP.const_mul 20)).add (hR.const_mul 4)).add
    (hS.const_mul 8)
  have b := (((a.add ((hL.const_mul 20).mul hP)).add ((hP.pow 2).const_mul 12)).add
    ((hL.pow 2).const_mul 12)).add ((hR.pow 2).const_mul 6)
  have c := (((b.add ((hS.pow 2).const_mul 16)).add ((hL.const_mul 16).mul hR)).add
    ((hL.const_mul 28).mul hS)).add ((hP.const_mul 16).mul hR)
  refine (c.add ((hP.const_mul 28).mul hS)).congr_deriv ?_
  unfold slope table
  ring

variable (G : KineticMatrix) (t : ℝ) (k l : Grid 4)

def current (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  polarized (gauss G t 1) (Twist.heatLeg G t) k l

theorem current_eq :
    current G t k l = slope 1 (Twist.heatLeg G t l) (Twist.heatLeg G t k)
      (Twist.heatLeg G t (k+l)) (Twist.heatLeg G t (k-l))
      1 (gauss G t 1 l) (gauss G t 1 k) (gauss G t 1 (k+l)) (gauss G t 1 (k-l)) := by
  have he (m) : gauss G t 1 (-m) = gauss G t 1 m := by rw [gauss,gauss,arg_neg]
  have hz : gauss G t 1 0 = 1 := by simp [gauss,arg,matrixForm,periodicFrequency,gridPoint]
  rw [current,polarized_eq he (Twist.even G t),(Twist.origin G t).1,hz]

theorem leg_deriv (i : Grid 4) :
    HasDerivAt (fun u => Twist.heatLeg G (radiusTime u) i)
      (2*gauss G (radiusTime t) 1 i-2*Twist.heatLeg G (radiusTime t) i) t := by
  simpa only [Twist.heatLeg,gauss,arg,neg_mul,one_mul,axisValue] using
    (cutoff_deriv (axisValue G i) t)

theorem oriented_deriv :
    HasDerivAt (fun u => radiusTime u ^ 2 * oriented G (radiusTime u) k l)
      (2*radiusTime t ^ 2 * current G (radiusTime t) k l) t := by
  have h := table_deriv (leg_deriv G t l) (leg_deriv G t k) (leg_deriv G t (k+l))
    (leg_deriv G t (k-l))
  refine (((Mass.radius_deriv t).pow 2).mul h).congr_deriv ?_
  rw [current_eq]
  ring

theorem chart_deriv {p : ℝ → ℝ} {v : ℝ} (h : HasDerivAt p v t) :
    HasDerivAt (fun u => (radiusTime u)^2 * p u^3 * oriented G (radiusTime u) k l)
      (2*(radiusTime t)^2 * (p t)^3 * current G (radiusTime t) k l +
        3*(radiusTime t)^2 * (p t)^2 * v * oriented G (radiusTime t) k l) t := by
  simp_rw [mul_right_comm _ (p _ ^ 3)]
  refine ((oriented_deriv G t k l).mul (h.pow 3)).congr_deriv ?_
  ring

end FourPoint
end Critical.TwoLoop.Physical.Character

