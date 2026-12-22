import Critical.AlarmMorreyPast
import Critical.AlarmMarkedDense

/-! Scale-correct estimates on the actual prefix. A fixed number of
backsteps loses only a fixed factor in squared radius, even if the
subtraction saturates at the first mesh point. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


private theorem toll_bound {p : Course (Space Ω) m}
    (hr : p.Origin W φ L B) (hl : 2 ≤ p.i.length) :
    p.toll ≤ q.setup.loss.K * (256*q.setup.M)/p.i.length := by
  let l := p.i.length
  have h : 0 < l := p.i.length_pos
  have hm := q.setup.nonneg
  have hk : 0 ≤ q.setup.loss.K := by
    refine le_trans ?_ q.setup.capacity
    have hg := Real.log_pos (show 1 < 1+q.setup.g by linarith only [q.setup.ratio])
    positivity
  have hc : (p.r.k:ℝ) ≤ q.setup.loss.K*l :=
    p.r.count.trans (mul_le_mul_of_nonneg_left hr.start.low hk)
  have he : l/2 ≤ (⌊l⌋₊:ℝ) := by
    change 2 ≤ l at hl
    linarith only [hl,Nat.lt_floor_add_one l]
  refine (mul_le_mul hc (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 64*q.setup.M) (by positivity : 0 < (l/2)^2)
    (pow_le_pow_left₀ (by positivity) he 2)) (by positivity) (by positivity)).trans_eq ?_
  change _ = _ / l
  field_simp
  ring

theorem toll_small (hr : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop) :
    Tendsto (fun n => (v n).p.toll) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => q.setup.loss.K*(256*q.setup.M)/length v n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  refine squeeze_zero' (.of_forall fun _ => Course.toll_nonneg _) ?_ hu
  filter_upwards [hl.eventually (eventually_ge_atTop 2)] with n hn
  exact toll_bound (hr n) hn

namespace Track
variable {v₀ : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω}
    (x : Track v₀ ω) (d : ℕ)

theorem exact_time : (x.level d).s = v₀.p.r.t (v₀.j-d+1) := by
  cases d with
  | zero => rfl
  | succ d => exact x.time _

theorem bottom :
    ((1+q.setup.g)^d)⁻¹*v₀.time ≤ (x.level d).s := by
  have hg := q.setup.ratio
  rw [inv_mul_le_iff₀ (by positivity)]
  induction d with
  | zero => rw [pow_zero,one_mul]; exact le_rfl
  | succ d ih =>
    rw [x.exact_time] at ih
    rw [pow_succ,mul_assoc,x.exact_time]
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    by_cases h : d < v₀.j
    · rw [show v₀.j-d+1 = (v₀.j-(d+1)+1)+1 by omega]
      exact (v₀.p.r.step _ ((show v₀.j-(d+1)+1 ≤ v₀.j by omega).trans_lt v₀.inside)).2
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt h),
        Nat.sub_eq_zero_of_le ((le_of_not_gt h).trans (Nat.le_succ d))]
      exact le_mul_of_one_le_left (v₀.p.r.pos _).le (le_add_of_nonneg_right hg.le)

theorem source_bound (f : EuclideanRealL2) :
    ‖(x.level d).A (x.u d f)‖ ≤ (v₀.site.window ω).L^2*((1+(10*q.setup.δ)⁻¹)*‖f‖) := by
  let y := x.level d
  let w := v₀.site.window ω
  let D := 10*q.setup.δ
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have hh : Local.op w.a y.A y.s (x.u d f) = ((w.t⁻¹:ℝ):ℂ) • w.view.adjoint f :=
    y.stage.eqn.apply_inverse _
  rw [Local.op_apply] at hh
  have hR : ‖Screen.corr w.a y.s (x.u d f)‖ ≤ y.s⁻¹*(y.s/w.t/D*‖f‖) :=
    ((Screen.corr w.a y.s).le_opNorm _).trans
      (mul_le_mul (TestingScale.corr_size w.a y.stage.pos)
        (y.bound_ratio hd f) (norm_nonneg _) (inv_nonneg.mpr y.stage.pos.le))
  change ‖y.A (x.u d f)‖ ≤ w.L^2*((1+D⁻¹)*‖f‖)
  rw [eq_sub_of_add_eq hh]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr w.pos.le)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (w.lift_norm f)
    (inv_nonneg.mpr w.pos.le)) hR).trans_eq ?_
  rw [show w.L^2 = w.t⁻¹ by rw [← w.inv_sq,inv_inv]]
  have := y.stage.pos
  have hw := w.pos
  field_simp [hd.ne',hw.ne']
  ring

end Track
end Critical.Shield.Alarm

