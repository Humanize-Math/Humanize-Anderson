import Critical.AlarmAlignBody

/-! Reconstruction in the physical clock and kinetic coordinates.
The chosen mass width is independent of the line parameter and
contains a uniform multiple of the microscopic variance at both ends. -/
noncomputable section
namespace Critical.Trajectory.Body.Link
open Set Filter Topology Lifts FixedMass Modes
set_option maxHeartbeats 365000

variable {N β J D U M c y : ℝ} {a : MatrixData}

def root (a : MatrixData) := Real.sqrt (G (0,0,a)).det

def point (y : ℝ) (a : MatrixData) (c : ℝ) : Body :=
  (c, Real.sqrt (2*Real.pi^2 * root a / y), a)

def width (M N : ℝ) := M/N/(Real.exp (-N))^2

theorem root_cont : Continuous root := by
  let f (z : MatrixData) := G (0,0,z)
  have hc : Continuous f := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_G i j).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact hc.matrix_det.sqrt

private theorem root_det :
    ∀ᶠ N : ℝ in atTop, ∀ x : Body, ‖kinetic x‖ ≤ 1/Real.sqrt N →
      Real.sqrt (G x).det ∈ Ioo (15/16:ℝ) (17/16) := by
  let f (z : Lifts.MatrixData) := G (0,0,z)
  have hc : Continuous f := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_G i j).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have he : f 0 = 1 := by ext i j; simp [f,G]
  have hb : (fun z => Real.sqrt (f z).det) ⁻¹' Ioo (15/16:ℝ) (17/16) ∈ 𝓝 0 :=
    hc.matrix_det.sqrt.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [he,Matrix.det_one,Real.sqrt_one]; constructor <;> norm_num))
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp hb
  have hs : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with N hn
  intro x hx
  exact he' (show kinetic x ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball,dist_zero_right]
    exact hx.trans_lt hn)


structure Window (D M N : ℝ) : Prop where
  pos : 0 < N
  large : 256 ≤ N
  small : D/N ≤ 1/Real.sqrt N
  room : M ≤ N
  close : ∀ a : MatrixData, ‖a‖ ≤ D/N → root a ∈ Ioo (15/16:ℝ) (17/16)

theorem sufficient (D M : ℝ) : ∀ᶠ N in atTop, Window D M N := by
  filter_upwards [root_det,eventually_ge_atTop (256:ℝ),eventually_ge_atTop (D^2),
    eventually_ge_atTop M] with N hn hl hh hm
  have hp : 0 < N := by linarith only [hl]
  have hs : D/N ≤ 1/Real.sqrt N := by
    rw [div_le_div_iff₀ hp (Real.sqrt_pos.mpr hp),one_mul]
    exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hh) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hp.le)
  exact ⟨hp,hl,hs,hm,fun a ha => hn (0,0,a) (ha.trans hs)⟩

theorem clock_range (hb : β ≤ 1) (hn : 0 < N) (hy : |y/N-1| ≤ 2*β/1000) :
    3/4*N ≤ y ∧ y ≤ 5/4*N := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  exact ⟨(le_div_iff₀ hn).mp (by linarith only [h₁,hb]),
    (div_le_iff₀ hn).mp (by linarith only [h₂,hb])⟩

theorem clock_value (hy : 0 < y) (ha : 0 < root a) :
    clock (point y a c) = y := by
  change 2*Real.pi^2/(Real.sqrt (2*Real.pi^2*root a/y))^2 * root a = y
  rw [Real.sq_sqrt (by positivity)]
  have := Real.pi_pos
  field_simp
  ring

theorem strength (hn : 0 < N) (hy : 3/4*N ≤ y ∧ y ≤ 5/4*N)
    (ha : root a ∈ Ioo (15/16:ℝ) (17/16)) :
    (point y a c).2.1 * Real.sqrt N ∈ Icc Real.pi (2*Real.pi) := by
  have hp : 0 < y := by linarith only [hy.1,hn]
  have hh : 0 < root a := by linarith only [ha.1]
  have h0 := Real.pi_pos
  have h₁ : y ≤ 2*root a*N := by
    linarith only [hn,hy.2,mul_lt_mul_of_pos_right ha.1 hn]
  have h₂ : 2*root a*N ≤ 4*y := by
    linarith only [hn,hy.1,mul_lt_mul_of_pos_right ha.2 hn]
  let z := Real.sqrt (2*Real.pi^2 * root a / y) * Real.sqrt N
  have he : z^2 = (2*Real.pi^2 * root a * N) / y := by
    unfold z
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hn.le,
      div_mul_eq_mul_div]
  have hz : 0 ≤ z := by unfold z; positivity
  change Real.pi ≤ z ∧ z ≤ 2*Real.pi
  constructor
  · rw [← sq_le_sq₀ h0.le hz,he,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg Real.pi)]
  · rw [← sq_le_sq₀ hz (by positivity),he,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg Real.pi)]

theorem variance_window {g : ℝ} (h : g*Real.sqrt N ∈ Icc Real.pi (2*Real.pi))
    (hn : 0 < N) : 1/N ≤ g^2 ∧ g^2 ≤ (2*Real.pi)^2/N := by
  have he : 1 ≤ g*Real.sqrt N := (by linarith only [Real.two_le_pi] : 1 ≤ Real.pi).trans h.1
  have hh := pow_le_pow_left₀ zero_le_one he 2
  have hu := pow_le_pow_left₀ (zero_le_one.trans he) h.2 2
  rw [one_pow,mul_pow,Real.sq_sqrt hn.le] at hh
  rw [mul_pow,Real.sq_sqrt hn.le] at hu
  exact ⟨(div_le_iff₀ hn).mpr hh,(le_div_iff₀ hn).mpr hu⟩

theorem width_pos (hm : 0 < M) (hn : 0 < N) : 0 < width M N := by unfold width; positivity

theorem wide {g : ℝ} (h : g*Real.sqrt N ∈ Icc Real.pi (2*Real.pi))
    (hn : 0 < N) (hu : 0 ≤ U) (hm : U*(2*Real.pi)^2 < M) :
    U*g^2/(Real.exp (-N))^2 < width M N := by
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos (Real.exp_pos _))
  refine (mul_le_mul_of_nonneg_left (variance_window h hn).2 hu).trans_lt ?_
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right hm hn

theorem Window.safe (w : Window D M N) (hb : β ≤ 1) (hm : 0 < M) (hj : M < J)
    (hy : |y/N-1| ≤ 2*β/1000) (ha : ‖a‖ ≤ D/N)
    (hc : c ∈ Icc (1-width M N) (1+width M N)) :
    Safe β J N (point y a c) := by
  have hp := w.pos
  have hs := strength (c := c) hp (clock_range hb hp hy) (w.close _ ha)
  have hu : |c-1| ≤ width M N := by
    rw [abs_le]
    constructor <;> linarith only [hc.1,hc.2]
  have hk := ha.trans w.small
  have h₁ : 0 < y := by linarith only [hp,(clock_range hb hp hy).1]
  have h₂ : 0 < root a := by linarith only [(w.close _ ha).1]
  refine ⟨⟨hs,?_,hk.trans ?_⟩,hu.trans_lt ?_,?_,hk⟩
  · change |c| ≤ _
    have ht : width M N ≤ Real.exp (2*N) := by
      unfold width
      rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)* -N = -(2*N) by push_cast; ring,
        Real.exp_neg,div_inv_eq_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hp).mpr w.room)
    have he := Real.one_le_exp_iff.mpr (by linarith only [hp] : 0 ≤ 2*N)
    rw [abs_le]
    constructor <;> linarith only [he,ht,hc.1,hc.2]
  · exact one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [w.large]))
  · refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos (Real.exp_pos _))
    exact (div_lt_div_of_pos_right hj hp).trans_le
      ((by rw [mul_one_div] : J/N = J*(1/N)).trans_le
        (mul_le_mul_of_nonneg_left (variance_window hs hp).1 (hm.trans hj).le))
  · change |clock (point y a c)/N-1| ≤ _
    rwa [clock_value h₁ h₂]

end Critical.Trajectory.Body.Link

