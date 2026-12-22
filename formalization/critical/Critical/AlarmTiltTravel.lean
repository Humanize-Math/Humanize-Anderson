import Critical.AlarmTiltMotion

/-! Continuation requires open segments only. In particular there
is no assumption here that any of the recorded endpoints has already
passed the alarm tests. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmTiltTravelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {q φ W B s m u d mesh align}
    {scope : Alarm.Course (Space Ω) m → Prop} {R : ℝ} {box : MassBox φ}

theorem OffSteps.window (hsteps : q.OffSteps φ W d B s m mesh align u scope R)
    (ha : SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12)) (hB : 0 < B) :
    q.WindowSteps φ W d B s m mesh align u scope R := by
  have prof : m.Profiles := ha.family.elim fun f => f.profiles
  obtain ⟨κ₀,hκ,T,hT⟩ := ha.small
  have he : ∀ᶠ N in atTop, q.OffEstimate φ W d B s m scope κ₀ N := by
    filter_upwards [eventually_ge_atTop T] with N hN
    intro i c x G hG hn r hs
    have hu := ha.origin _ (hs hn r)
    exact hT _ _ _ _ _ _ _ (hN.trans hu.start.low) (hs hn r)
  obtain ⟨J,hJ⟩ := q.ball_estimate φ W d B s m scope hB prof ha.origin ha.trust hκ hκ
  obtain ⟨C,a,f,hC,steps⟩ := hsteps
  have h₀ := q.recovery φ W d B s m scope hB prof ha.origin ha.trust J f
  obtain ⟨k,hk⟩ := eventually_atTop.mp (scale_tendsto.eventually
    (he.and ((hJ f).and (h₀.and (eventually_ge_atTop 1)))))
  refine ⟨C,max a (Ladder.price (2*J)),J,hC,le_max_right _ _,?_⟩
  filter_upwards [steps,eventually_ge_atTop k] with j hj hkj
  filter_upwards [hj] with i hi hready b hb x hx
  obtain ⟨hf,hu⟩ := hi hready b hb hx
  refine ⟨hf,?_⟩
  intro l hjl hli hl hv
  obtain ⟨h₁,h₂,h₃⟩ := hu l hjl hli hl hv
  have hkl := hkj.trans hjl
  obtain ⟨e,b,r,g⟩ := hk l hkl
  obtain ⟨e',b',r',_⟩ := hk (l+1) (hkl.trans (Nat.le_succ l))
  exact ⟨h₁,((h₂.ball e e').packed b b' g).scoped r r' g hli,h₃⟩


theorem travel_control
    (hl : 0 < q.L) (hr : 0 < q.rate) (hs : 20*q.rate ≤ 1) (hm : 0 < q.massRate)
    (hp : 0 < q.η) (hq : q.η < 1)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hf : q.LastRecord d u) (ha : m.ReadyBasis φ (q.L+1) B) (h₁ : q.SinglePath u)
    (hd : SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12)) (hB : 0 < B)
    (test : ∀ R : ℝ, 0 < R → q.OffSteps φ W d B s m mesh align u scope R) :
    Control (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u := by
  have prof : m.Profiles := hd.family.elim fun f => f.profiles
  suffices hh : q.TrackData φ W d B s m mesh align u from
    (hh.continuation hB prof ha.normalized h₁).path.control
  refine ⟨hl,hr,hs,hm,hp,hq,⟨box,hist.mono fun _ h _ => h⟩,hf,?_⟩
  intro R hR
  obtain ⟨C,a,J,hC,hJ,steps⟩ := (test R hR).window hd hB
  obtain ⟨T,ht⟩ := hd.uniform
  have hu : q.UniformAlarms φ W d B s m scope T := by
    intro N i c x G hG hl hv
    exact (ht _ _ _ _ _ hl hv).1
  refine ⟨C,a,J,hC,hJ,?_⟩
  filter_upwards [steps,scale_tendsto.eventually (eventually_ge_atTop T)] with j hj htop
  filter_upwards [hj] with i hi
  intro hready b hb x hx
  obtain ⟨hf,hs⟩ := hi hready b hb hx
  refine ⟨hf,?_⟩
  intro l hjl hli hl hv
  obtain ⟨h₁,h₂,h₃⟩ := hs l hjl hli hl hv
  exact ⟨h₁,h₂.samples hu (htop.trans (scale_mono hjl)) hli,h₃⟩


theorem safe_travel (h : Control (q.model φ W) φ W u) (hR : 0 < R) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R →
      ∀ k ∈ Finset.Ico j i.last, q.valid i ((q.plan i).base+i.width*b) k ∧
        |q.measuredShift i b k| ≤ 2*R+1 := by
  let z := q.model φ W
  obtain ⟨C,hC,hstep⟩ := h.localStep R hR
  filter_upwards [hstep,Paths.continue_bounded hC h.power h.massRate hR.le] with j hj hcont
  filter_upwards [hj,h.strips] with i hi hs b hb k hk
  obtain ⟨hjk,hk⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hstart,hadj⟩ := hi ((z.plan i).safe hs) b hb
  have hv : V z i b (z.last i) = b := if_neg (lt_irrefl _)
  have hh := hcont (z.last i) (hjk.trans hk.le) (V z i b) (Alive z i b) hstart
    (by rw [hv]; exact hb) (fun l hjl hlk hl hb => ⟨(hadj l hjl hlk hl hb).1,
      (hadj l hjl hlk hl hb).2.1.bound⟩)
  have hh' := hh k hjk hk.le
  rw [← q.V_measured φ W i b k]
  exact ⟨hh'.1,hh'.2.1⟩

end Critical.Trajectory.Chart
