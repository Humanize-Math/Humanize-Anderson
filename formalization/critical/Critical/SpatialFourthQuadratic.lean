import Critical.SpatialFourthScale

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthQuadraticFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthQuadraticProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))


open Method
open scoped ENNReal
namespace Fourth
local notation "V" => UnitTorusL2
local notation "α" => matrixHeat G hG


theorem Cost.product (h : Cost u A)
    (f : C(UnitTorus,ℂ)) (hC : 0 ≤ C) (hf : (∫ x, ‖f x‖^2 ∂ν) ≤ C^2) :
    Integrable (fun x => ‖f x‖*‖u x‖^2) ν ∧
    (∫ x, ‖f x‖*‖u x‖^2 ∂ν) ≤ C*Real.sqrt A := by
  have hi : Integrable (fun x => ‖f x‖^2) ν :=
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Integrable (fun x => (‖u x‖^2)^2) ν := by
    simpa only [← pow_mul] using h.1
  have hu := (memLp_two_iff_integrable_sq f.continuous.norm.aestronglyMeasurable).mpr hi
  have hv := (memLp_two_iff_integrable_sq
    ((Lp.stronglyMeasurable u).norm.pow 2).aestronglyMeasurable).mpr he
  refine ⟨hu.integrable_mul hv,?_⟩
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun z => ‖f z‖) (g := fun z => ‖u z‖^2)
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => sq_nonneg _)
    (by simpa using hu) (by simpa using hv)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,← pow_mul] at hs
  exact hs.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hC,hf⟩) (Real.sqrt_le_sqrt h.2)
    (Real.sqrt_nonneg _) hC)

theorem Cost.quadratic (h : Cost u A)
    (f : C(UnitTorus,ℂ)) (hC : 0 ≤ C) (hf : (∫ x, ‖f x‖^2 ∂ν) ≤ C^2) :
    ‖⟪torusMultiplication f u,u⟫_ℂ‖ ≤ C*Real.sqrt A := by
  obtain ⟨hi,hb⟩ := h.product f hC hf
  rw [L2.inner_def]
  refine (norm_integral_le_of_norm_le hi ?_).trans hb
  filter_upwards [torusMultiplication_coe f u] with x hx
  rw [hx]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_mul]; ring)

theorem Cost.bilinear {v : V} (h : Cost u A) (hv : Cost v A)
    (f : C(UnitTorus,ℂ)) (hC : 0 ≤ C) (hf : (∫ x, ‖f x‖^2 ∂ν) ≤ C^2) :
    ‖⟪torusMultiplication f u,v⟫_ℂ‖ ≤ C*Real.sqrt A := by
  obtain ⟨hi,hb⟩ := h.product f hC hf
  obtain ⟨hi',hb'⟩ := hv.product f hC hf
  rw [L2.inner_def]
  refine (norm_integral_le_of_norm_le ((hi.add hi').div_const 2) ?_).trans ?_
  · filter_upwards [torusMultiplication_coe f u] with x hx
    rw [hx,Pi.add_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_mul]
    linarith only [mul_nonneg (norm_nonneg (f x)) (sq_nonneg (‖u x‖-‖v x‖))]
  simp only [Pi.add_apply,integral_div,integral_add hi hi']
  linarith only [hb,hb']

end Fourth
end Critical.Shield.Spatial
