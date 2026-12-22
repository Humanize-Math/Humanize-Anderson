import Critical.SpatialInitial

/-! Changing the exponential slope of an a priori all-center bound.
Packing is used here only for the initial and the remote scales. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ η w : ℝ}

def convertCost (κ η : ℝ) :=
  Real.exp (η/3+κ*(1+2*Real.pi)) * packing (η/3)

theorem convert_nn (κ η : ℝ) : 0 ≤ convertCost κ η :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => by unfold Mass.shell; positivity)

theorem slice_shift (hs : 0 < s) (hu : s ≤ 1) (hw : 0 < w) (hv : w ≤ 1) (hl : s ≤ 2*w)
    (hk : 0 ≤ κ) (he : 0 < η) (p : Cover w) (i : Fin p.n) (x : UnitTorus) (u : UnitTorusL2) :
    W x s η (slice p i u) ≤
      Real.exp (η/3+κ*(1+2*Real.pi)) * Real.exp (-(η/3)*(dist x (p.center i)/w)) *
        W (p.center i) w κ u := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (radial x s η)) (slice p i u),
    torusMultiplication_coe (unitTorusExponentialWeight (radial (p.center i) w κ)) u,
    slice_ae p i u] with y h₁ h₂ h₃
  rw [Decay.weight,Decay.weight,h₁,h₂,norm_mul,norm_mul,h₃]
  by_cases hy : y ∈ p.label ⁻¹' ({i} : Set (Fin p.n))
  swap
  · rw [Set.indicator_of_not_mem hy,norm_zero,mul_zero]
    positivity
  rw [Set.indicator_of_mem hy]
  change ‖(Real.exp (radial x s η y):ℂ)‖ * ‖u y‖ ≤ _ *
    (‖(Real.exp (radial (p.center i) w κ y):ℂ)‖ * ‖u y‖)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hnear := site_radius p i hy
  have h₀ : -radial (p.center i) w κ y ≤ κ*(1+2*Real.pi) := by
    change - (- screeningDistanceWeight _ _ _ _) ≤ _
    rw [neg_neg]
    refine (screeningDistanceWeight_bounds _ y hw hv hk).2.trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ 2*Real.pi)) w)
      (by positivity : 0 ≤ κ/w)).trans_eq (by field_simp; ring)
  have hc : radial x s η y ≤ -(η/3)*(dist x y/w) := by
    have hh := (screeningDistanceWeight_bounds x y hs hu he.le).1
    rw [dist_comm y x] at hh
    refine (neg_le_neg hh).trans ?_
    rw [show -(η/s*(2*dist x y/3)) = -(η/3)*(2*dist x y/s) by ring]
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    rw [div_le_div_iff₀ hw hs]
    exact (mul_le_mul_of_nonneg_left hl dist_nonneg).trans_eq (by ring)
  have hj : dist x (p.center i)/w ≤ dist x y/w + 1 := by
    rw [div_le_iff₀ hw,add_mul,div_mul_cancel₀ _ hw.ne',one_mul]
    exact (dist_triangle _ _ _).trans (add_le_add_left hnear _)
  linarith only [h₀,hc,mul_le_mul_of_nonneg_left hj he.le]

theorem W_convert (hs : 0 < s) (hu : s ≤ 1) (hw : 0 < w) (hv : w ≤ 1) (hl : s ≤ 2*w)
    (hk : 0 ≤ κ) (he : 0 < η) (hA : 0 ≤ A) (h : ∀ x, W x w κ u ≤ A) (x : UnitTorus) :
    W x s η u ≤ convertCost κ η * A := by
  obtain ⟨p⟩ := Seed.cover hw
  conv_lhs => rw [← slice_sum p u]
  rw [W,map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ =>
    (slice_shift hs hu hw hv hl hk he p i x u).trans
      (mul_le_mul_of_nonneg_left (h _) (by positivity)))).trans ?_)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (decay_sum p hw hv (by positivity : 0 < η/3) x) (Real.exp_pos _).le) hA

end Critical.Shield.Spatial
