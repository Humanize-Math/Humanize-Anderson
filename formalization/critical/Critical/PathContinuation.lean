import Critical.PathRange

/-! Continuation along bounded displacements, measured using the actual
masked inverses of the same mesh at both dyadic radii and at the true
cutoff. No free choice of a calibrated mass derivative is required. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ) (u : ℝ)

structure TrackData : Prop where
  size : 0 < q.L
  rate : 0 < q.rate
  small : 20*q.rate ≤ 1
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  shooting : ∃ b : MassBox φ, ∀ᶠ i in Cutoff.approach u,
    b.Initial i → Nonempty ((q.plan i).History b (Seed.copy W 0) i)
  last : q.LastRecord d u
  steps : ∀ R : ℝ, 0 < R → ∃ (C a : ℝ) (J : ℕ), 7 ≤ C ∧ Ladder.price (2*J) ≤ a ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (q.plan i).Ready →
      ∀ b : ℝ, |b| ≤ R →
        let x := (q.plan i).base + i.width*b
        x ∈ Set.Ioo (q.plan i).I.1 (q.plan i).I.2 →
        q.valid i x i.last ∧ ∀ l, j ≤ l → l < i.last →
          q.valid i x (l+1) → |q.measuredShift i b (l+1)| ≤ 2*R+1 →
          q.valid i x l ∧
          q.AdjacentSamples φ W d B s m mesh align i x l C a J ∧
          RealAxis.Resets φ (Seed.copy W 0) (q.vertex φ (Seed.copy W 0) i x l)
            (q.vertex φ (Seed.copy W 0) i x (l+1)) (scale l) C q.rate

variable {q φ W d B s m mesh align u}

theorem TrackData.continuation (h : q.TrackData φ W d B s m mesh align u)
    (hB : 0 < B) (profiles : m.Profiles) (norms : Collar.normalized m)
    (run : q.SinglePath u) : q.Continuation φ (Seed.copy W 0) u := by
  refine ⟨h.rate,h.small,h.massRate,h.power,h.shooting,
    q.trackDirections φ W d B s m mesh align,?_⟩
  intro R hR
  obtain ⟨box,history⟩ := h.shooting
  obtain ⟨C,a,J,hC,hJ,steps⟩ := h.steps R hR
  obtain ⟨D,hD,hrange⟩ := run.record_range s h.last hR
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (q.slope_reduction φ W d B s m mesh hB profiles norms hC hD h.upper hJ)
  obtain ⟨k',hk'⟩ := eventually_atTop.mp (reading_budget s.beta hC h.massRate)
  have he : 0 < 2*d.s.β/1000 := by have := s.beta; positivity
  refine ⟨C,by linarith only [hC],?_⟩
  filter_upwards [steps,hrange,eventually_ge_atTop k,eventually_ge_atTop k']
    with j h₁ h₂ h₃ h₄
  filter_upwards [h₁,h₂,history,box.initial,q.terminal_interval φ box h.size,
    terminal_corridor,Seed.defect he] with i hi hr hf hg hm hc hy
  intro hd b hb x hx
  have ht := hi hd b hb hx
  refine ⟨ht.1,?_⟩
  intro l hj hl hv hs
  obtain ⟨hvalid,ha,hreset⟩ := ht.2 l hj hl hv hs
  have hbox := (hf hg).some.box
  have hx' : x ∈ Shooting.points (box.ends i) := by
    rw [← hbox]
    exact Set.Ioo_subset_Icc_self hx
  have hb' : (q.plan i).base ∈ Shooting.points (box.ends i) := hbox ▸ hd.1.1
  exact ⟨hvalid,ha.radii (hk l (h₃.trans hj)) (hk' l (h₄.trans hj)) hD hc hy
    (hm _ hx') (hm _ hb') (hr b hb l hj hl),hreset⟩

end Critical.Trajectory.Chart
