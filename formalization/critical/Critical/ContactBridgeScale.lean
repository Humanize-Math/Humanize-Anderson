import Critical.ContactBridgeVector
import Critical.DecayWeight
import FixedMass.CumulantCrudeGeometry

/-! L² norm of one exponentially weighted bridge row. Half the
exponential is reserved for integration over the four-dimensional
torus. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

local notation "ν" => (volume : Measure UnitTorus)

theorem weighted_row {γ B : ℝ} (hγ : 0 < γ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → ∀ (x : UnitTorus) (u : UnitTorusL2),
      (∀ᵐ z ∂ν, ‖u z‖ ≤ (B / w^6)*Real.exp (-γ*(dist x z/w))) →
      ∀ (ψ : C(UnitTorus,ℝ)) (a : ℝ), (∀ z, ψ z ≤ a + γ/2*(dist x z/w)) →
        ‖Decay.weight ψ u‖ ≤ (C/w^4)*Real.exp a := by
  obtain ⟨D,hD,hd⟩ := exists_integral_unitTorus_radial_exp_le hγ
  refine ⟨B*Real.sqrt D,by positivity,?_⟩
  intro w hw x u h ψ a ha
  let f (z : UnitTorus) := Real.exp (-(γ * (dist x z / w)))
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, f z) ≤ D*w^4 := by
    rw [← integral_add_left_eq_self (μ := ν) f x]
    have hx (z : UnitTorus) : dist x (x+z) = dist z 0 := by
      rw [dist_comm]; simpa only [add_zero] using dist_add_left x z 0
    simpa only [f,hx] using hd hw
  let v := Decay.weight ψ u
  let A := B/w^6*Real.exp a
  have hj : Integrable (fun z => ‖v z‖^2) := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp v).1).mp (Lp.memLp v)
  have hk : ∀ᵐ z ∂ν, ‖v z‖^2 ≤ A^2*f z := by
    filter_upwards [h,torusMultiplication_coe (unitTorusExponentialWeight ψ) u] with z hz hv
    have hu : ‖v z‖ ≤ A*Real.exp (-(γ/2)*(dist x z/w)) := by
      unfold v Decay.weight
      rw [hv,norm_mul]
      change ‖(Real.exp (ψ z) : ℂ)‖ * ‖u z‖ ≤ _
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans ?_
      unfold A
      rw [mul_left_comm,mul_assoc (B/w^6),← Real.exp_add,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ha z])) (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
    unfold f
    rw [mul_pow,sq (Real.exp _),← Real.exp_add]
    congr 2
    ring
  apply (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp
  rw [← complexL2_integral_norm_sq]
  refine (integral_mono_ae hj (hi.const_mul (A^2)) hk).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  unfold A
  rw [mul_pow (B*Real.sqrt D/w^4),div_pow (B*Real.sqrt D),mul_pow B,Real.sq_sqrt hD]
  field_simp
  ring

end Critical.Trajectory.FirstContact.Contact
