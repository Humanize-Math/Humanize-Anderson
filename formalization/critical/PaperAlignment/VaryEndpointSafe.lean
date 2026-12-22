import PaperAlignment.VaryEndpointBody

/-! Initial admissibility is uniform in the whole physical mass
interval for the varying matrix and the actual coupling. The terminal
deviation tends to the given parameter, without a prescribed rate. -/
noncomputable section
namespace Critical.VaryEndpoint.Window
open PAM4D FixedMass MeasureTheory Modes Filter Topology Trajectory Shooting
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {ι : Type*} {l : Filter ι} {u : ℝ} {p : ι → Frame}
  (h : Window l u (fun n => (p n).i) (fun n => (p n).G))
include h

theorem clock_ratio : Tendsto (fun n => clock (p n).i (p n).G / (p n).i.length) l (𝓝 1) := by
  have ht := h.ratio.mul h.det
  rw [one_mul] at ht
  exact ht.congr' (.of_forall fun n => by unfold clock; ring)

theorem deviation :
    Tendsto (fun n => couplingClock (clock (p n).i (p n).G) - (p n).i.length) l (𝓝 u) := by
  have he := (h.reciprocal.sub ((clock_ratio h).log one_ne_zero |>.const_mul (21/32))).add_const u
  rw [Real.log_one,mul_zero,sub_zero,zero_add] at he
  refine he.congr' ?_
  filter_upwards [(clock_ratio h).eventually (lt_mem_nhds zero_lt_one)] with n hn
  have hp : 0 < clock (p n).i (p n).G :=
    (div_pos_iff_of_pos_right (p n).i.length_pos).mp hn
  rw [error,couplingClock,Real.log_div hp.ne' (p n).i.length_pos.ne']
  ring

theorem variance : Tendsto (fun n => (p n).i.variance) l (𝓝 0) := by
  have hy : Tendsto (fun n => (p n).i.y) l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h.length.eventually (eventually_ge_atTop (2*b))] with n hn
    linarith only [hn,(p n).band.lower]
  refine ((tendsto_const_nhds (x := 2*Real.pi^2)).div_atTop hy).congr' (.of_forall fun n => ?_)
  symm
  let i := (p n).i
  change (i.strength / Real.sqrt i.length)^2 = _ / (2 * Real.pi^2 * i.length / i.strength^2)
  rw [div_pow, Real.sq_sqrt i.length_pos.le]
  have hm := i.coupling_pos
  have hl := i.length_pos
  field_simp
  ring

theorem width {φ : UnitTorusMollifier} (b : MassBox φ) :
    ∀ᶠ n in l, ∀ c ∈ points (b.ends (p n).i), |c| ≤ 2*Real.exp (2*(p n).i.length) := by
  have ht := (variance h).const_mul b.M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n hi
  intro c hc
  let i := (p n).i
  have hh : |c-1| ≤ b.offset i := by
    change 1-b.offset i ≤ c ∧ c ≤ 1+b.offset i at hc
    rw [abs_le]
    constructor <;> linarith only [hc.1,hc.2]
  have hs := hh.trans (div_le_div_of_nonneg_right hi (sq_nonneg i.ε))
  rw [Seed.inv_sq] at hs
  have ha := abs_add_le (c-1) 1
  rw [sub_add_cancel,abs_one] at ha
  change |c| ≤ 2*Real.exp (2*i.length)
  linarith only [hs,ha,Real.add_one_le_exp (2*i.length),i.length_pos]

theorem root_box : ∀ᶠ n in l, matrixCube (p n).G (1/Real.sqrt (p n).i.length) := by
  obtain ⟨C,hC⟩ := h.size
  filter_upwards [hC,h.length.eventually (eventually_ge_atTop (C^2))] with n hn hu a b
  have hs := Real.le_sqrt_of_sq_le hu
  have hp := (p n).i.length_pos
  refine (hn a b).trans ?_
  rw [div_le_div_iff₀ hp (Real.sqrt_pos.mpr hp),one_mul]
  exact (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hp.le)

theorem safe {φ : UnitTorusMollifier} (b : MassBox φ) {β J : ℝ} (hb : 0 < β) (hj : b.M < J) :
    ∀ᶠ n in l, ∀ c ∈ points (b.ends (p n).i), Body.Safe β J (p n).i.length ((p n).body c) := by
  have ht := ((clock_ratio h).sub_const 1).abs
  rw [sub_self,abs_zero] at ht
  filter_upwards [width h b,root_box h,ht.eventually
    (ge_mem_nhds (by positivity : 0 < 2*β/1000))] with n hn hg hy
  intro c hc
  refine ⟨(p n).inside (hn _ hc),?_,?_,(p n).body_norm hg _⟩
  · rw [Body.entry_scale]
    exact Shield.Method.Vary.box_width φ b (p n).i hj hc
  · change |Body.clock ((p n).body c) / (p n).i.length - 1| ≤ _
    rw [Frame.body_clock]
    exact hy

theorem balanced {δ : ℝ} (hd : 0 < δ) (D₀ : ℝ) :
    ∃ D : ℝ, D₀ ≤ D ∧ 0 < D ∧ ∀ᶠ n in l, ∀ c : ℝ,
      Body.Balanced (couplingClock (clock (p n).i (p n).G) - (p n).i.length)
      D δ (p n).i.length (p n).i.length ((p n).body c) := by
  obtain ⟨C,hC⟩ := h.size
  let D := max D₀ (|C|+1)
  have he : |C|+1 ≤ D := le_max_right _ _
  have hp : 0 < D := (by positivity : 0 < |C|+1).trans_le he
  refine ⟨D,le_max_left _ _,hp,?_⟩
  filter_upwards [hC] with n hn
  refine (p n).body_balanced hp hd ?_
  intro a b
  exact (hn a b).trans (div_le_div_of_nonneg_right (by linarith [le_abs_self C])
    (p n).i.length_pos.le)

end Critical.VaryEndpoint.Window
