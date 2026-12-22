import PaperAlignment.InitialData
import PaperAlignment.AmplitudeMixed
import PaperAlignment.AmplitudeChart
import Critical.PivotForward

/-! Four original real parameters. Both mass and noise vary with the scalar multiplier d. -/

noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open Trajectory Trajectory.Body Lifts Shield.Method.Vary Tangent Tangent.Match Tangent.Origin
open scoped FixedMass NNReal
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {c Q d g r a b M C ε Λ N L : ℝ} {T : Readings MatrixData}
local notation "TV" => Velocity MatrixData

/-- The parameters supplied to the matrix-coordinate estimates. -/
def startScalars (r c g d l μ t u : ℝ) : TV :=
  (l,d*μ+(r^2*c)*u,d*t+2*g*u,u • scalarLine)

/-- Physical tangent of the original scalar family, written in scaled coordinates. -/
def startTrial (r c g d a b l μ t u : ℝ) : TV :=
  Tangent.Match.trial (r^2*(d*a)) (d^2*b) (d*g) (startScalars r c g d l μ t u)

theorem start_trial_forward (hr : 0 < r) (hd : 0 < d) (hg : 0 < g)
    (l μ t u : ℝ) :
    forward r (d*g) (startTrial r c g d a b l μ t u) =
      (-l,(u*c+d*(l*a+μ/r^2),u*g+d*((l*b+g*t)/(2*g)),u • scalarLine),0) := by
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl)
  · change (l*(r^2*(d*a))+(d*μ+r^2*c*u))/r^2 = _
    field_simp
    ring
  change (l*(d^2*b)+d*g*(d*t+2*g*u))/(2*(d*g)) = _
  field_simp
  ring

theorem start_trial_derivative (hr : 0 < r) (hd : 0 < d) (hQ : 0 < Q)
    (l μ t u : ℝ) (x : Body) :
    HasDerivAt (fun v : ℝ => (-(L+v*l),
      state (c+v*(l*a+μ/r^2)) (Q+v*(l*b+Real.sqrt Q*t)) (d+v*u),x))
      (forward r (d*Real.sqrt Q) (startTrial r c (Real.sqrt Q) d a b l μ t u)) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have hc := (h.mul_const (l*a+μ/r^2)).const_add c
  have hq := (h.mul_const (l*b+Real.sqrt Q*t)).const_add Q
  have hv := (h.mul_const u).const_add d
  have hm := hv.mul hc
  have hg := hv.mul (hq.sqrt (by simp [hQ.ne']))
  have he := (hv.sub_const 1).smul_const scalarLine
  have hl := ((h.mul_const l).const_add L).neg
  rw [start_trial_forward hr hd (Real.sqrt_pos.mpr hQ)]
  simpa only [one_mul,one_smul,zero_mul,add_zero,state] using
    hl.prodMk ((hm.prodMk (hg.prodMk he)).prodMk (hasDerivAt_const (0:ℝ) x))

theorem start_axis_scalar (u : ℝ) (Z : MatrixData) :
    |axisRead Z-u| ≤ ‖Z-u • scalarLine‖ := by
  have he : scalarLine (index 0 0) = 1 := by
    have hu := congrFun (congrFun (state_matrix 0 0 2) 0) 0
    change (1:KineticMatrix) 0 0 + ((2-1:ℝ) • scalarLine) (index 0 0) = _ at hu
    norm_num [principal] at hu
    linarith
  have h := norm_le_pi_norm (Z-u • scalarLine) (index 0 0)
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he,mul_one,Real.norm_eq_abs] at h
  exact h

theorem start_mass_noise (hd : 0 < d) (hu : d ≤ 2) (he : |d-1| ≤ ε)
    (hc : |r^2*c| ≤ ε) (hε : ε ≤ 1) (hg : 0 ≤ g) (hgu : g ≤ 1) (μ t u : ℝ) :
    |d*μ+(r^2*c)*u| ≤ 2*|μ|+|u| ∧ |d*t+2*g*u| ≤ 2*|t|+2*g*|u| ∧
    |d*μ+(r^2*c)*u|+|d*t+2*g*u|+|u| ≤ 6*(|μ|+|t|+|u|) ∧
    |d*μ+(r^2*c)*u-μ| ≤ ε*(|μ|+|u|) ∧
    |d*g*(d*t+2*g*u)-g*t| ≤ 3*ε*g*|t|+4*g^2*|u| := by
  have h₁ : |d*μ+(r^2*c)*u| ≤ 2*|μ|+|u| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hd]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
      (mul_le_of_le_one_left (abs_nonneg _) (hc.trans hε))
  have h₂ : |d*t+2*g*u| ≤ 2*|t|+2*g*|u| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_nonneg (by positivity : 0 ≤ 2*g)]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) le_rfl
  refine ⟨h₁,h₂,?_,?_,?_⟩
  · linarith only [h₁,h₂,mul_le_of_le_one_left (abs_nonneg u) hgu,abs_nonneg μ,abs_nonneg t,abs_nonneg u]
  · rw [show d*μ+(r^2*c)*u-μ = (d-1)*μ+(r^2*c)*u by ring,mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  rw [show d*g*(d*t+2*g*u)-g*t = (d+1)*(d-1)*g*t+2*d*g^2*u by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (2*d*g^2),abs_mul _ g,abs_mul (d+1),abs_of_pos (by positivity : 0 < d+1),
    abs_of_nonneg hg,abs_of_nonneg (by positivity : 0 ≤ 2*d*g^2)]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [hu] : d+1 ≤ 3) he (abs_nonneg _) (by norm_num)) hg) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hu] : 2*d ≤ 4)
      (sq_nonneg _)) (abs_nonneg _))

end Critical.Amplitude
end