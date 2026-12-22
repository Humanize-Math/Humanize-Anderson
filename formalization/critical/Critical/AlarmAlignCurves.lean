import Critical.AlarmAlignInput
import Critical.AlarmAlignWindow
import Critical.AlarmAlignHeld
import Critical.AlarmMountPins

/-! No additional observation at coincident aligned masses is
needed. The entire displacement curve is compared at once with the
original shooting midpoint, including both faces of its final arc. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmAlignCurvesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Vary MeanPath Vary.Batch
variable {q φ W B s m u d mesh align}
    {scope : Alarm.Course (Space Ω) m → Prop} {R C σ : ℝ} {box : MassBox φ}



variable {A J : ℝ} {K : ℕ}

theorem OffSteps.curves (h : q.OffSteps φ W d B s m (q.radialChoice d B s) align u scope R)
    (hctrl : Control (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hR : 0 < R) (hA : 0 < A) (hl : q.L = 2)
    (hj : massPrice φ B A < J) (hp : q.SinglePath u)
    (hc : ContinuousData q u K) (hs : Started q W φ m B u J A K)
    (hw : ∀ᶠ N in atTop, ∀ b : Gauge W φ m B N, b.Works (J+1) A ∧
      1/Real.sqrt N ≤ d.s.β/256) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := (q.plan i).base+i.width*b
      Half.Around m W φ (2*A) B (q.point k (q.record i x k)) := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hw.and ((Gauge.absorb s.beta hA (2*R+5)).and
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3))))))
  filter_upwards [h.raw_pair hctrl hist hR,hp.guard hR,Guard.range q u s.beta,
    eventually_ge_atTop K,scale_tendsto.eventually (eventually_ge_atTop T)]
    with j h₁ h₂ h₃ hK hT
  filter_upwards [h₁,h₂,h₃,hc,hs] with i hpair hguard hwin hcont hstart
  intro b hb k hk
  let z (t : ℝ) := q.record i ((q.plan i).base+i.width*(t*b)) k
  have hz : z 0 = q.record i (q.plan i).base k := by simp only [z,zero_mul,mul_zero,add_zero]
  have hz' : z 1 = q.record i ((q.plan i).base+i.width*b) k := by simp only [z,one_mul]
  obtain ⟨he,hk'⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hw,ha,hh⟩ := ht _ (hT.trans (scale_mono he))
  obtain ⟨hx,g,hg,hm⟩ := hstart _ (hK.trans he) hk'
  obtain ⟨hw,hβ⟩ := hw g
  have htb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |t*b| ≤ R := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hb
  dsimp only
  rw [← hz']
  apply hw.window (mesh := q.radialChoice d B s) hj hh hl hβ
    (hg.agrees hl) ha z
  · exact ((hcont k (hK.trans he) hk').comp
      (show Continuous (fun t : ℝ => (q.plan i).base+i.width*(t*b)) by fun_prop)).continuousOn
  · intro t h₁
    exact (hwin _ _ he hk' (hguard _ (htb _ h₁) k he hk'.le)).2
  · rw [hz]; exact hx
  · rw [hz]; exact hm
  intro t h₁
  rw [hz]
  exact hpair _ (htb _ h₁) k hk

theorem OffSteps.exceptional (h : q.OffSteps φ W d B s m (q.radialChoice d B s) align u scope R)
    (hctrl : Control (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hR : 0 < R) (hA : 0 < A) (hl : q.L = 2)
    (hj : massPrice φ B A < J) (hp : q.SinglePath u)
    (hc : ContinuousData q u K) (hs : Started q W φ m B u J A K)
    (hw : ∀ᶠ N in atTop, ∀ b : Gauge W φ m B N, b.Works (J+1) A ∧
      1/Real.sqrt N ≤ d.s.β/256) :
    q.Exceptional φ W B s m align u R (2*A) := by
  constructor
  filter_upwards [h.curves hctrl hist hR hA hl hj hp hc hs hw] with j hj
  filter_upwards [hj] with i hi
  intro b hb k hk _ _ _ _ _ _ _ _
  exact hi b hb k hk

end Critical.Trajectory.Chart

