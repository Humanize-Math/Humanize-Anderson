import Critical.AlarmMountAround

/-! No adjustment of the alignment is made. Only an exactly
collapsed comparison at a displaced physical point, without the
nearby base observation, needs a further witness. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmMountPinsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β : ℝ} (B : ℝ) (s : Seed.Plan β) (m : Method s.setup)
  (u : ℝ)



variable {q φ W B s m u} {R J A T : ℝ}
    {d : LocalPlan (q.rate/2)} {s' : Seed.Plan d.s.β} {m' : Method s'.setup}
    {mesh : q.RadialChoice d B s'} {align : ℕ → Record.Box → Record.Box → ℝ}
    {box : MassBox φ} {rates : FirstContact.Contact.Rates} {e : TailRange} {H : ℝ}




structure Exceptional (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (B : ℝ) (s : Seed.Plan β) (m : Method s.setup)
    (align : ℕ → Record.Box → Record.Box → ℝ) (u R A : ℝ) : Prop where
  recorded : ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let p := q.point k (q.record i x k)
      let z := q.point k (q.record i (q.plan i).base k)
      q.valid i x k → q.trackMass align i x k = p.c →
      b ≠ 0 → |b| ≤ Real.exp (-(q.massRate/2)*scale k) →
      ¬ Method.Half.Related β p z → Method.Half.Around m W φ A B p

theorem Exceptional.all {K : ℕ} {scope : Alarm.Course (Space Ω) m' → Prop} (h : q.Exceptional φ W B s' m' align u R A)
    (hc : Vary.Batch.Centers q φ W m' B u A K)
    (ht : q.OffSteps φ W d B s' m' mesh align u scope R)
    (hctrl : Control (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hR : 0 < R) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let p := q.point k (q.record i x k)
      q.valid i x k → q.trackMass align i x k = p.c →
        Method.Half.Around m' W φ A B p := by
  filter_upwards [h.recorded,ht.pinned hctrl hist hR,eventually_ge_atTop K]
    with j hj ht hk
  filter_upwards [hj,ht,hc] with i hi hp hc
  intro b hb k hl x p hv he
  let z := q.point k (q.record i (q.plan i).base k)
  by_cases hr : Method.Half.Related d.s.β p z
  · obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hl
    exact (hc k (hk.trans hl) hu).around p z hr
  have hn : b ≠ 0 := by
    intro he
    have hh : x = (q.plan i).base := by
      change (q.plan i).base + i.width*b = (q.plan i).base
      rw [he,mul_zero,add_zero]
    apply hr
    change Method.Half.Related d.s.β (q.point k (q.record i x k)) z
    rw [hh]
    exact Method.Half.Related.refl z
  exact hi b hb k hl hv he hn (hp b hb k hl he) hr

end Critical.Trajectory.Chart
