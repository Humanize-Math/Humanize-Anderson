import Critical.SpatialChange

/-! Scale-correct cost of the local field and the later changes. -/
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
variable {κ t η δ b γ K B : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
  (y : Contact Z δ) (z : Z)

theorem increment_bound (ha : y.a = matrixHeat G hG) (ht : 0 < t) (hS : y.S = 3*t)
    (hs : 0 < s) (hv : y.S = s^2) (h : Smooth s κ C) (h' : Smooth s η C)
    (hg : y.WeightedGreen s κ z) (u : UnitTorusDomain) (x : UnitTorus) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hslot : ∀ f, W x s κ (slot y z f) ≤ B*K*W x s η f) :
    ‖value hG ht u x - value hG (by positivity : 0 < 4*t) u x‖ ≤
      48*C^2*B*K*(W x s η u/s^2) + 6*C/δ * W x s κ (y.b.A z u) := by
  let v := heat y.a (y.S-y.S/4) u
  let w := slot y z v
  have hd := y.pos
  have hC := h.nn
  have hp := y.positive
  have h₀ : t ≤ s^2 := by linarith only [ht,hS,hv]
  have h₁ : 0 < t-y.S/4 := by linarith
  have h₂ : W x s η v ≤ 2*C*W x s η u := by
    unfold v
    rw [ha]
    exact h'.heat_bound hG (by linarith only [hp]) (by linarith only [hv,hp]) _ _
  have h₃ : W x s κ w ≤ B*K*(2*C*W x s η u) :=
    (hslot v).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ : W x s κ (green y.a y.S w) ≤ 2*y.S*(B*K*(2*C*W x s η u)) := by
    rw [ha]
    exact (h.free hG hp hv.le _ _).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [increment_point hG y z ha ht hS u x]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le]
    have h₅ := h.observe hG h₁ (by linarith only [h₀,hp]) x (green y.a y.S w)
    have h₆ := h₅.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    have h₇ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ y.S⁻¹)
    unfold w v at h₇
    refine h₇.trans_eq ?_
    rw [show t-y.S/4 = y.S/12 by linarith only [hS],hv]
    field_simp
    ring
  · have hh : W x s κ (y.G z (y.b.A z u)) ≤ (2/δ*s^2) * W x s κ (y.b.A z u) :=
      hg x _
    refine (h.observe hG ht h₀ _ _).trans
      ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
    rw [← hv,hS]
    field_simp
    ring

theorem residual (r : Contact Z δ) (he : y.b.ref.D = r.b.ref.D)
    {f : UnitTorusL2} (u : UnitTorusDomain) (hu : r.T z u = f) :
    y.b.A z u = (f - r.a.L r.s u) - (r.b.V z - y.b.V z) u := by
  rw [← hu,Contact.T,screened_apply,add_sub_cancel_right,
    Sample.apply,Sample.apply,he,ContinuousLinearMap.sub_apply]
  abel

theorem residual_weight (r : Contact Z δ) (he : y.b.ref.D = r.b.ref.D)
    {f : UnitTorusL2} (u : UnitTorusDomain) (hu : r.T z u = f) (x : UnitTorus)
    (s κ : ℝ) :
    W x s κ (y.b.A z u) ≤ W x s κ (f-r.a.L r.s u) +
      W x s κ ((r.b.V z-y.b.V z) u) := by
  rw [residual y z r he u hu,W,map_sub]
  exact norm_sub_le _ _

end Critical.Shield.Spatial
