import Critical.BornEnergy
import Critical.BornDefect
import Critical.BornBudget

/-! Only the action of the non-Gaussian perturbations on one
linear trial state enters the scalar estimate. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornTrialPerturbFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
variable {A J : ℝ}

def insertionWave (g c : ℝ) (z : Ω) : UnitTorusL2 :=
  let Y := freeNoise φ W i g z
  (y.S:ℂ) • (y.bare z-Y+massDrift c) (trial (y.a.shortGreen y.s) Y oneMode)

theorem price_point {g c : ℝ} (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (ha : 0 < A) (hs : y.S * |c-1| ≤ J*A) (z : Ω) :
    y.S*‖probeValue (remainder φ W i y g c) 0 z‖ ≤ bill A J δ⁻¹
      (‖insertionWave φ W i y g c z‖^2) (‖wave φ W i h y.S g z‖^2)
      (‖quadraticWave φ W i h y.S g z‖^2) := by
  let Y := freeNoise φ W i g z
  let K := y.a.shortGreen y.s
  let v := K (Y oneMode)
  have he : wave φ W i h y.S g z = v := by
    have hh : Shield.Alarm.Mass.green (matrixHeat Q h) y.S = y.a.shortGreen y.s := by
      rw [← hy,Shield.Alarm.Mass.green,Contact.S,RealAxis.HeatSymbol.time,
        Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]
    rw [wave,hh]
  have hw : ‖trial K Y oneMode‖ ≤ 1 + ‖v‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [show ‖oneMode‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one 0])
  have hg : ‖y.G z‖ ≤ y.S*δ⁻¹ := by rw [← div_eq_mul_inv];exact (y.solve z).choose_spec.2
  have hm (f : UnitTorusL2) : y.S*‖massDrift c f‖ ≤ J*A*‖f‖ := by
    rw [massDrift,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have hh := trial_error φ W i y g c z oneMode
  dsimp only at hh
  change y.S*‖⟪oneMode,remainder φ W i y g c z oneMode⟫_ℂ‖ ≤ _
  rw [hh,quadraticWave,insertionWave,he]
  simp only [norm_smul,Complex.norm_real,Real.norm_of_nonneg y.positive.le]
  exact vector_bill ha (inv_nonneg.mpr y.pos.le) y.positive hg hm hw
    (defect_split K (y.bare z) Y (massDrift c) oneMode)

end Critical.Trajectory.FirstContact.Outer
