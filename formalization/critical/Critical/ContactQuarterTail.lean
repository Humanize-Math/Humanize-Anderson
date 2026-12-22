import Critical.ContactQuarterDecay
import Critical.AlarmShell

/-! Compact approximations to both reduced heat sources in a
polarized matrix element. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Decay Shield.Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {w κ γ C : ℝ}

structure LocalRows (f : UnitTorus → UnitTorusL2) (w C γ : ℝ) : Prop where
  bound : ∀ x, ‖f x‖ ≤ C/w^4
  close : ∀ x R, Close (f x) x (R*w) (C/w^4 * Real.exp (-(γ*R)))

theorem localRows_of_weight {f : UnitTorus → UnitTorusL2}
    (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (h : ∀ x, ‖Decay.weight (-radial x w κ) (f x)‖ ≤ C/w^4) :
    LocalRows f w C (2*κ/3) := by
  simp only [radial,neg_neg] at h
  constructor
  · intro x
    refine le_trans ?_ (h x)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [torusMultiplication_coe
      (unitTorusExponentialWeight (screeningDistanceWeight x w κ)) (f x)] with z hz
    rw [Decay.weight,hz,norm_mul]
    change ‖f x z‖ ≤ ‖(Real.exp (screeningDistanceWeight x w κ z):ℂ)‖ * ‖f x z‖
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr
      (le_trans (by positivity) (screeningDistanceWeight_bounds x z hw hu hk.le).1))
  · intro x R
    rw [mul_comm _ (Real.exp _),← neg_mul]
    exact close_source hw hu hk.le R (h x)

theorem quarter_local :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Ω δ),
      y.a = matrixHeat G hG → y.S = w^2 → LocalRows y.quarterVector w C γ := by
  obtain ⟨C,γ,hC,hγ,h⟩ := quarter_rows (Ω := Ω) (δ := δ)
  let κ := γ/2/(2*Real.pi+1)
  have hk : 0 < κ := by unfold κ; positivity
  have he : κ*(2*Real.pi+1) = γ/2 := div_mul_cancel₀ _ (by positivity)
  have hl : 2*Real.pi*κ ≤ γ/2 := by linarith only [hk,he]
  have hr : 2*κ/3 ≤ γ/2 := by linarith only [hk,he,mul_pos Real.pi_pos hk]
  refine ⟨C*Real.exp κ,2*κ/3,by positivity,by positivity,?_⟩
  intro w hw hu hp G hG y ha ht
  apply localRows_of_weight hw hu hk
  intro x
  exact (h hw hu hp hk hl hr hG y ha ht x x).1.trans_eq (by ring)

end Critical.Trajectory.FirstContact.Contact
