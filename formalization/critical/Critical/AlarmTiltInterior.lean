import Critical.AlarmTiltTerminal

/-! The terminal comparison at unit displacement already tests an
open interval containing the half-displacement. Its preceding tests
hold on every admissible grid, even if the terminal point itself is
an excluded endpoint of the comparison interval. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmTiltInteriorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ)
  (u : ℝ)



variable {q φ W B s m u d mesh align} {box : MassBox φ}
    {scope : Alarm.Course (Space Ω) m → Prop}

theorem OffSteps.interior (h : q.OffSteps φ W d B s m mesh align u scope 1)
    (hL : 0 < q.L)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i)) :
    ∀ᶠ i in Cutoff.approach u, ∀ hn r,
      scope (q.original φ W B s m i hn r (parameter (q.model φ (Seed.copy W 0)) i (1/2))) := by
  obtain ⟨C,a,f,_,steps⟩ := h
  obtain ⟨j,hj⟩ := steps.exists
  filter_upwards [hj,history,box.faces (Seed.copy W 0),Plan.corridor box (Seed.copy W 0) 1,
    q.terminal_interval φ box hL,terminal_corridor,
    (q.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop j)]
    with i hi hist face corr inter hc hlast
  intro hn r
  change j < i.last at hlast
  let k := i.last - 1
  have hk : k+1 = i.last := Nat.sub_add_cancel (by omega)
  let x := (q.plan i).base+i.width*1
  have hx := corr (q.plan i) hist.some (hist.some.ready face).1 1 (by norm_num)
  obtain ⟨hv,hl⟩ := hi (hist.some.ready face) 1 (by norm_num) hx
  have hu : |q.measuredShift i 1 (k+1)| ≤ 2*1+1 := by
    rw [measuredShift,if_neg (by omega)]
    norm_num
  have ho := (hl k (by omega) (by omega) (by rw [hk]; exact hv) hu).2.1.2.2.2 hk
  unfold OffOriginal at ho
  rw [hk] at ho
  rw [hist.some.box] at hx
  have hx' : |x| ≤ q.L*Real.exp (2*i.length) := inter x ⟨hx.1.le,hx.2.le⟩
  let p := q.terminalPoint i x hc hx'
  have ha := ho.1 hc hx' ⟨r⟩ hn
  let c := parameter (q.model φ (Seed.copy W 0)) i (1/2)
  have hc' : c ∈ uIoo (q.plan i).base p.c := by
    change (q.plan i).base + i.width*(1/2) ∈ uIoo (q.plan i).base ((q.plan i).base+i.width*1)
    rw [uIoo_of_lt (by linarith only [i.width_pos])]
    exact ⟨by linarith only [i.width_pos],by linarith only [i.width_pos]⟩
  have he := (ha.1 c hc').1 hn r
  simpa only [original,p,terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one] using he

end Critical.Trajectory.Chart
