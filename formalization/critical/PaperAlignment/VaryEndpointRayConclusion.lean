import PaperAlignment.VaryEndpointRayTrace

/-! The moving endpoint theorem on the isotropic ray with the original
nonlinear finite-cutoff detector. No rate of convergence to the limiting
mass displacement is required. -/
noncomputable section
namespace Critical.VaryEndpoint.Ray
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u : ℝ} {ν : ℝ → Law} {p : ℕ → Frame} {c : ℕ → ℝ} {m : ℝ}
  (r : Ray p u)

theorem identity (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : Frame) (c : ℝ) :
    (c - p.referenceMass φ W) / p.i.width / p.factor +
       (p.referenceMass φ W - p.factor * referenceMass φ W p.flat) /
         (p.factor * p.flat.width) =
       (c/p.factor - referenceMass φ W p.flat) / p.flat.width := by
  rw [p.flat_width]
  have hw := p.i.width_pos
  have ha := p.factor_pos
  field_simp
  ring

include r
theorem offset (h : KernelFamily φ W u ν)
    (hc : Tendsto (fun n => (c n - (p n).referenceMass φ W) / (p n).i.width) atTop (𝓝 m)) :
    Tendsto (fun n => (c n/(p n).factor - referenceMass φ W (p n).flat) /
      (p n).flat.width) atTop (𝓝 m) := by
  have ht := (hc.div r.factor one_ne_zero).add (r.center h)
  rw [div_one,add_zero] at ht
  exact ht.congr' (.of_forall fun n => identity φ W (p n) (c n))

theorem moving (h : KernelFamily φ W u ν)
    (hc : Tendsto (fun n => (c n - (p n).referenceMass φ W) / (p n).i.width) atTop (𝓝 m)) :
    Tendsto (fun n => (p n).law φ W (c n)) atTop (𝓝 (ν m)) :=
  r.moving_raw h (r.offset h hc)

theorem orders (h : KernelFamily φ W u ν)
    (hc : Tendsto (fun n => (c n - (p n).referenceMass φ W) / (p n).i.width) atTop (𝓝 m))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => orderLaw t ((p n).law φ W (c n))) atTop (𝓝 (orderLaw t (ν m))) := by
  have he := family_orders h r.flat (c := fun n => c n/(p n).factor) (r.offset h hc) ht
  apply (tendsto_dilate he r.inv_factor).congr'
  filter_upwards [r.law φ W] with n hn
  rw [hn,orderLaw_dilate (inv_ne_zero (p n).factor_pos.ne')]

theorem escape (h : KernelFamily φ W u ν)
    (hc : Tendsto (fun n => |(c n - (p n).referenceMass φ W) / (p n).i.width|) atTop atTop) :
    Tendsto (fun n => score ((p n).law φ W (c n))) atTop (𝓝 0) := by
  apply r.escape_raw h
  have he := r.center h
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_atTop.1 hc) (2*(|b|+1)),
    r.factor.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    he.abs.eventually (ge_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with n hn ha hd
  rw [← identity]
  let x := (c n - (p n).referenceMass φ W) / (p n).i.width
  let y := ((p n).referenceMass φ W - (p n).factor * referenceMass φ W (p n).flat) /
      ((p n).factor * (p n).flat.width)
  have hlo : |b| + 1 ≤ |x / (p n).factor| := by
    rw [abs_div,abs_of_pos (p n).factor_pos,le_div_iff₀ (p n).factor_pos,mul_comm]
    exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans hn
  have hu : |x / (p n).factor| ≤ |x / (p n).factor + y| + |y| := by
    simpa only [add_sub_cancel_right] using abs_sub (x / (p n).factor + y) y
  change |y| ≤ 1 at hd
  change b ≤ |x / (p n).factor + y|
  linarith only [hu,hlo,hd,le_abs_self b]

theorem escape_probability (h : KernelFamily φ W u ν)
    (hc : Tendsto (fun n => |(c n - (p n).referenceMass φ W) / (p n).i.width|) atTop atTop)
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (P : Measure Ω).real
      {x | δ ≤ ‖to94 (kernel16 ((p n).value φ W (c n) x))‖}) atTop (𝓝 0) := by
  have he := Critical.escape_probability (μ := fun n => (p n).law φ W (c n)) (r.escape h hc) hd
  have hm : MeasurableSet {x : Fourier | δ ≤ ‖to94 x‖} :=
    measurableSet_le measurable_const (lower_continuous _).norm.measurable
  refine he.congr' (.of_forall fun n => ?_)
  have hk : Measurable (fun x => kernel16 ((p n).value φ W (c n) x)) :=
    ((p n).point (c n)).original_measurable φ W
  rw [Measure.real,← (p n).law_eq φ W (c n),Measure.map_apply hk hm]
  rfl

end Critical.VaryEndpoint.Ray
