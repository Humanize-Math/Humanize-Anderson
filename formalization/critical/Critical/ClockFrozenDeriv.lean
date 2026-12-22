import Critical.ClockFrozenResponse

/-! Local openness of the gap and a genuine derivative of the re-measured diagonal at fixed input. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Frozen
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

open Quadrature Trajectory.Body LinearFlow.Meter
variable {d : Modes.Sample Z} {b v : Trajectory.Body} {M t : ℝ}
local notation "πₖ" => Trajectory.Body.kinetic

variable {c : Coordinates.Kinetic}

theorem gap_change (h : Secure d t c M)
    {u : Coordinates.Kinetic} (hu : ‖u‖ ≤ 1/8)
    (hs : ‖screen t c - screen t u‖ ≤ 1/(2*M)) :
    Secure d t u (2*M) := by
  have hm := h.amount
  refine ⟨h.positive,hu,by positivity,?_⟩
  intro z f
  let v : UnitTorusL2 := f
  let U := screen t c - screen t u
  have hb : (⟪U v,v⟫_ℂ).re ≤ 1/(2*M) * ‖v‖^2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (norm_nonneg _)
  have he : addBounded (d.A z) (screen t c) f =
      addBounded (d.A z) (screen t u) f + U v := by
    change d.A z f + screen t c v = d.A z f + screen t u v + (screen t c - screen t u) v
    rw [ContinuousLinearMap.sub_apply]
    abel
  have hh := h.gap z f
  rw [he,inner_add_left,Complex.add_re] at hh
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < 2*M)] at hb
  change ‖v‖^2 ≤ 2*M*(⟪addBounded (d.A z) (screen t u) f,v⟫_ℂ).re
  dsimp only [v] at *
  linarith only [hh,hb]

theorem secure_near (h : Secure d t c M)
    (hc : ‖c‖ < 1/8) (v : Coordinates.Kinetic) :
    ∀ᶠ u : ℝ in 𝓝 0, Secure d t (c+u • v) (2*M) := by
  have hm := h.amount
  have hs := (screen_jet h.positive hc v).continuousAt
  have ht := ((continuous_const (y:=screen t c)).continuousAt.sub hs).norm
  have hv : Continuous (fun u : ℝ => ‖c+u • v‖) := by fun_prop
  have hu : ∀ᶠ u : ℝ in 𝓝 0, ‖screen t c - screen t (c+u • v)‖ < 1/(2*M) :=
    ht.eventually (gt_mem_nhds (by simp only [zero_smul,add_zero,sub_self,norm_zero]; positivity))
  filter_upwards [hu,hv.continuousAt.eventually (gt_mem_nhds (by simpa using hc :
    ‖c+(0:ℝ) • v‖ < 1/8))] with u hu hk
  exact gap_change h hk.le hu.le

theorem entry_derivative (h : Secure d (radiusTime x) (πₖ b) M)
    (g : LinearFlow.Meter.Frame d (πₖ b)) (hb : ‖πₖ b‖ < 1/8)
    (v : Trajectory.Body) (m : Grid 4) (z : Z) :
    HasDerivAt (fun u : ℝ =>
      ordinary d (radiusTime x) (πₖ b+u • πₖ v) m z)
      (move (G b) (G (b+v)-G b) x (field d x b z) m) 0 := by
  have ht := h.positive
  have hn := ref_deriv ht (πₖ b) (πₖ v) 0 m (by simpa using hb.le)
  have hr : HasDerivAt (fun u : ℝ => reaction d (radiusTime x) (πₖ b+u • πₖ v) z)
      (-(reaction d (radiusTime x) (πₖ b) z * screenJet (radiusTime x) (πₖ b) (πₖ v) *
        reaction d (radiusTime x) (πₖ b) z)) 0 := by
    have hu := response_deriv (R:=fun u : ℝ => reaction d (radiusTime x) (πₖ b+u • πₖ v) z)
      (A:=d.A z) ((secure_near h hb (πₖ v)).mono fun u hu => (hu.solve z).1)
      (screen_jet ht hb (πₖ v))
    simpa only [zero_smul,add_zero] using hu
  rw [identify_jet h g hb]
  simp only [zero_smul,add_zero] at hn
  have hr' := diagonal_deriv (e:=torusOperatorMode 1 m) (R:=fun u : ℝ =>
    reaction d (radiusTime x) (πₖ b+u • πₖ v) z)
    hn (by simpa only [zero_smul,add_zero] using (refSum_pos ht hb.le m).ne')
    (by simpa only [zero_smul,add_zero] using hr)
    (by simpa only [zero_smul,add_zero] using h.symmetric z)
    (jet_symm ht hb.le (πₖ v)) (harmonics_mode (slopeAt_sum ht hb.le (πₖ v)) m)
    ((torusOperatorMode_orthonormal 1).norm_eq_one m)
  simpa only [zero_smul,add_zero] using hr'

end Critical.TwoLoop.Physical.Frozen
