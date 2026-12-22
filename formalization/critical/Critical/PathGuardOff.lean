import Critical.PathGuardRange
import Critical.JointOffWindow

/-! Changing the validity predicate preserves all bounded comparisons.
In the spatial tests the antecedent becomes stronger. In the comparison
of successive scales the extra conclusion follows from propagation. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u β B C δ x : ℝ} {q : Chart} {s : Seed.Plan β} {m : Method s.setup}
  {i : Cutoff} {j : ℕ}


variable {d : LocalPlan (q.rate/2)} {p : Seed.Plan d.s.β} {n : Method p.setup}
  {mesh : q.RadialChoice d B p} {align : ℕ → Record.Box → Record.Box → ℝ}
  {scope : Alarm.Course (Space Ω) n → Prop} {R : ℝ}

theorem SpatialTests.guarded (h : q.SpatialTests φ W u d B p n mesh) :
    q.guarded.SpatialTests φ W u d B p n mesh := by
  intro i a x hi ha
  obtain ⟨t,v,ht,ht₁,ht₂,ht₃,hd,h⟩ := h i a x hi ha
  refine ⟨t,v,ht,ht₁,ht₂,ht₃,hd,?_⟩
  filter_upwards [h] with j hj
  filter_upwards [hj] with k hk hv
  exact hk hv.1

theorem OffSteps.guarded (h : q.OffSteps φ W d B p n mesh align u scope R)
    (hs : q.SinglePath u) (hr : 0 < R) :
    q.guarded.OffSteps φ W d B p n mesh align u scope R := by
  obtain ⟨C,a,f,hC,h⟩ := h
  refine ⟨C,a,f,hC,?_⟩
  filter_upwards [h,hs.guard hr] with j hj hg
  filter_upwards [hj,hg] with i hi hg hready b hb x hx
  obtain ⟨h₀,h₁⟩ := hi hready b hb hx
  refine ⟨⟨h₀,Guard.last ..⟩,?_⟩
  intro l hjl hli hv hm
  obtain ⟨ha,hb',hc⟩ := h₁ l hjl hli hv.1 hm
  exact ⟨⟨ha,hg b hb l hjl hli.le⟩,hb',hc⟩

theorem SinglePath.guarded (h : q.SinglePath u) : q.guarded.SinglePath u := by
  intro R hr
  obtain ⟨K,δ,c,h₁,h₂,h₃,h₄,hh⟩ := h R hr
  refine ⟨K,δ,c,h₁,h₂,h₃,h₄,?_⟩
  filter_upwards [hh] with j hj
  filter_upwards [hj] with i hi a ha
  intro x l hl hu
  obtain ⟨p,r,b,hp,hr,hu,hv,ht,hg,hw⟩ := hi a ha l hl hu
  exact ⟨p,r,b,⟨hp.length,hp.coefficient,hp.variance⟩,⟨hr.length,hr.coefficient,hr.variance⟩,
    hu,hv,ht,hg,hw⟩

theorem OffTests.guarded (h : q.OffTests φ W d B p n mesh align u) :
    q.guarded.OffTests φ W d B p n mesh align u := by
  obtain ⟨σ,hσ,hp⟩ := h.tests
  refine ⟨h.size,h.rate,h.small,h.massRate,h.power,h.upper,h.shooting,h.last,h.basis,h.high,
    h.clip,h.single.guarded,h.short.guarded,σ,hσ,?_⟩
  intro R hr
  obtain ⟨s,M,hM,hM',ha,hb,hc,hd⟩ := hp R hr
  refine ⟨s,M,hM,hM',⟨ha.terminal,?_⟩,hb,hc.guarded h.single hr,hd⟩
  filter_upwards [ha.recorded] with j hj
  filter_upwards [hj] with i hi a h k hk
  dsimp only
  intro hv
  exact hi a h k hk hv.1

end Critical.Trajectory.Chart
