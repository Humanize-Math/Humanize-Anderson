import Critical.LoopKineticRadial
import Critical.OriginJetNoise

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartJetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)

theorem jet_eq (x : Coordinates 4) :
    jetProfile φ x = TwoLoop.Return.velocity φ x := by
  have hh := (derivative_at φ (show 0 < Real.exp (-0) from Real.exp_pos _) x).scomp 0
    ((hasDerivAt_id' (0:ℝ)).neg.exp)
  have he (t : ℝ) : realMollifierDilation4 (Real.exp (-t)) φ.φ x =
      Real.exp t^4 * φ.φ (Real.exp t • x) := by
    rw [realMollifierDilation4,Real.exp_neg,inv_pow,inv_inv,inv_inv]
  simp only [Function.comp_def,he,neg_zero,Real.exp_zero,one_smul,smul_eq_mul] at hh
  simpa [jetProfile] using hh.unique (velocity_deriv φ x 0)

variable {φ}
theorem cancel (d : JetSplit φ) : d.a = d.b := by
  have h := velocity_mass φ
  simp_rw [← jet_eq,d.value] at h
  rw [integral_sub ((density_int d.up).const_mul _) ((density_int d.down).const_mul _),
    integral_const_mul,integral_const_mul,d.up.mass,d.down.mass] at h
  linarith only [h]

open TwoLoop.Return.Kinetic
variable (φ)
theorem transform_small (ε : ℝ) (k : I) :
    ‖transform φ (ε • periodicFrequency 1 k) - 1‖ ≤ 2*φ.radius^2*ε^2*frequency k := by
  let ξ := ε • periodicFrequency 1 k
  have h (x : Coordinates 4) : φ.φ x - (twisted φ ξ x).re ≤ φ.φ x * (2*φ.radius^2*squareSum ξ) := by
    by_cases hx : φ.radius < ‖x‖
    · simp [twisted,φ.support x hx]
    simp only [twisted,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [← mul_one_sub]
    refine mul_le_mul_of_nonneg_left ((character_price ξ x).trans ?_) (φ.nonneg x)
    linarith only [mul_le_mul_of_nonneg_left (square_bound φ x (not_lt.mp hx)) (squareSum_nonneg ξ)]
  have he := integral_mono ((density_int φ).sub (twisted_int φ ξ).re)
    ((density_int φ).mul_const _) h
  simp only [Pi.sub_apply] at he
  rw [integral_sub (density_int φ) (twisted_int φ ξ).re,integral_re (twisted_int φ ξ),
    integral_mul_const,φ.mass,one_mul] at he
  change 1-(transform φ ξ).re ≤ _ at he
  rw [← real_transform φ ξ,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      ((Complex.re_le_norm _).trans (transform_norm φ ξ)))]
  exact he.trans_eq (by unfold ξ; rw [squareSum_smul,mul_assoc (2*φ.radius^2)];rfl)

end Critical.Trajectory.FirstContact.Outer.Start
