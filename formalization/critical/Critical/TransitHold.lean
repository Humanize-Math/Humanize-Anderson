import Critical.TransitExact

/-! A switch between two physical readings within the exponential
tolerance is a single constant piece of the transport partition. -/
noncomputable section
namespace Critical.Secant
open Filter MeasureTheory
set_option maxHeartbeats 150000

theorem single_switch {x y C N κ : ℝ} (hc : 1 ≤ C) (hn : 1 ≤ N)
    (h : |y-x| ≤ Real.exp (-(8*κ)*N)) : Held x y C N κ := by
  refine ⟨1,fun k => if k = 0 then x else y,fun _ _ => x,fun _ => 0,
    by simp,by simp,?_,?_,?_⟩
  · rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hn)
  · simp only [Finset.sum_const_zero]
    linarith only [hn]
  intro i hi
  have he : i = 0 := by omega
  subst i
  refine ⟨le_rfl,?_,by simpa only [zero_add,Nat.one_ne_zero,if_false,if_true,
    sub_self,norm_zero,add_zero,Real.norm_eq_abs] using h⟩
  refine ⟨continuous_const,⟨0,(LipschitzWith.const x).lipschitzOnWith⟩,fun _ => 0,
    Eventually.of_forall (fun t => hasDerivAt_const t x),?_⟩
  exact Eventually.of_forall (fun _ _ => by simp)

end Critical.Secant
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance transitHoldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)
  (scope : Alarm.Course (Space Ω) m → Prop)
  (align : ℕ → Record.Box → Record.Box → ℝ)

def localMean (j : ℕ) (z : Record.Box) : ℝ :=
  let p := q.point j z
  q.physicalMean φ W d B s m (q.radialChoice d B s) j p.i p.G p.c

def ExactAt (j : ℕ) (z : Record.Box) : Prop :=
  q.unscaled d j z = q.localMean φ W d B s m j z

theorem exact_at (i : Cutoff) (x : ℝ) (j : ℕ)
    (h : q.stored i x j = q.marker φ W d B s m j (q.record i x j)) :
    q.ExactAt φ W d B s m j (q.record i x j) := by
  have hn := Real.rpow_pos_of_pos (mul_pos s.beta (scale_pos j)) (1/4:ℝ)
  unfold ExactAt unscaled
  change -q.stored i x j / (d.s.β*scale j)^(1/4:ℝ) = _
  rw [h,marker]
  simp only [signedMean,neg_mul,neg_neg,localMean,mul_div_cancel_left₀ _ hn.ne']

end Critical.Trajectory.Chart
