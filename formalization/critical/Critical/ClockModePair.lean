import Critical.ClockModeStable

/-! The covariance defect in the two stable weighted Fourier seminorms. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}






open Quadrature
namespace Valid
variable [IsProbabilityMeasure μ] (h : Valid r j)
include h
local notation "I" => Icc (r.logRadius j) (r.logRadius (j+1))

theorem kinetic_cont (k : Grid 4) :
    ContinuousOn (fun u => axisValue (shift r j u) k) I := by
  have hd (i q : Fin 4) : ContinuousOn (fun s => diff (fun m => M r j m s) i q) I :=
    ((h.cont 0).1.sub (((h.cont (direction i q)).1.add
      (h.cont (-(direction i q))).1).div_const 2)).div_const unit
  have he (i q : Fin 4) : ContinuousOn (fun u => shift r j u i q) I := by
    by_cases h : i = q
    · simp only [shift,matrix,Matrix.of_apply,Critical.Coordinates.extract,if_pos h]
      exact hd i i
    · simp only [shift,matrix,Matrix.of_apply,Critical.Coordinates.extract,if_neg h]
      exact (((hd i q).sub (hd i i)).sub (hd q q)).div_const 2
  simp only [axisValue,matrixForm]
  exact continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _
    (fun q _ => ((he i q).mul continuousOn_const).mul continuousOn_const))

theorem defect_cont (G : KineticMatrix) (k l : Grid 4) (hp : ∀ t ∈ I, 0 < r.profile j t) :
    ContinuousOn (fun u => Backward.covarianceDefect r j G u k l) I := by
  have h₀ : ContinuousOn radiusTime I := by unfold radiusTime; fun_prop
  have he (m) : Continuous (fun t => cutoff (arg G (radiusTime t) m)) :=
    continuous_iff_continuousAt.mpr fun t => (cutoff_deriv (axisValue G m) t).continuousAt
  have hh : Continuous (fun t => shape G (radiusTime t) k l) :=
    continuous_iff_continuousAt.mpr fun t => (shape_deriv G k l t).continuousAt
  refine (h.axis_cont k l hp).sub ?_
  exact ((continuousOn_const.add (((h.scalar_cont G).mul continuousOn_const).mul
      hh.continuousOn)).sub ((continuousOn_const.mul (h₀.mul (h.kinetic_cont l))).mul
        (he l).continuousOn)).sub
          ((continuousOn_const.mul (h₀.mul (h.kinetic_cont k))).mul (he k).continuousOn)

end Valid

namespace Stable

def damp (G : KineticMatrix) (k : Grid 4) (t : ℝ) :=
  Real.exp (-(arg G (radiusTime t) k/4))

def multiplier (G : KineticMatrix) (k : Grid 4) (t : ℝ) :=
  2+arg G (radiusTime t) k/2

def seminorm (G : KineticMatrix) (k : Grid 4) (t : ℝ) (x : ℝ) :=
  damp G k t*x/radiusTime t

theorem damp_deriv (G : KineticMatrix) (k : Grid 4) (t : ℝ) :
    HasDerivAt (damp G k) (-(arg G (radiusTime t) k/2)*damp G k t) t := by
  convert ((((Mass.radius_deriv t).mul_const (axisValue G k)).div_const 4).neg.exp) using 1
  unfold damp arg axisValue
  ring

theorem seminorm_deriv {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a t) (G : KineticMatrix)
    (k : Grid 4) :
    HasDerivAt (fun u => seminorm G k u (f u))
      (-(multiplier G k t)*seminorm G k t (f t) + seminorm G k t a) t := by
  have hp := Mass.pos t
  convert ((damp_deriv G k t).mul hf).div (Mass.radius_deriv t) hp.ne' using 1
  unfold multiplier seminorm
  field_simp
  ring

theorem seminorm_cont {f : ℝ → ℝ} {A : Set ℝ} (hf : ContinuousOn f A) (G : KineticMatrix)
    (k : Grid 4) :
    ContinuousOn (fun u => seminorm G k u (f u)) A :=
  ((show Continuous (damp G k) from continuous_iff_continuousAt.mpr fun t => (damp_deriv G k t).continuousAt).continuousOn.mul
    hf).div (show ContinuousOn radiusTime A by unfold radiusTime; fun_prop)
      (fun t _ => (Mass.pos t).ne')

def pairValue (r : v.Retained) (G : KineticMatrix) (k : Grid 4) (j : ℕ) (t : ℝ) :=
  seminorm G k t (Backward.covarianceDefect r j G t 0 k)/(1+axisValue G k)

def axisValueAt (r : v.Retained) (G : KineticMatrix) (m k : Grid 4) (j : ℕ) (t : ℝ) :=
  let R := Backward.covarianceDefect r j G t
  seminorm G k t ((R m k+R (-m) k)/2-R 0 k)

def pairCost (r : v.Retained) (G : KineticMatrix) (k : Grid 4) (j : ℕ) (t : ℝ) :=
  seminorm G k t (pairSource r j G t 0 k)/(1+axisValue G k)

def axisCost (r : v.Retained) (G : KineticMatrix) (m k : Grid 4) (j : ℕ) (t : ℝ) :=
  let R := pairSource r j G t
  seminorm G k t ((R m k+R (-m) k)/2-R 0 k)

end Stable
end Critical.TwoLoop.Physical

