import Critical.PathScope
import Critical.AlarmCloudPaths
import Critical.ShortRunResult

/-! All samples of a bounded window use a common family of courses.
This includes the original terminal segment and intermediate masses
of the comparison. The uniform constant can depend on the window. -/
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
  (scope : Alarm.Course (Space Ω) m → Prop)

def WindowSteps (R : ℝ) : Prop :=
  ∃ (C a : ℝ) (J : ℕ), 7 ≤ C ∧ Ladder.price (2*J) ≤ a ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (q.plan i).Ready →
      ∀ b : ℝ, |b| ≤ R →
        let x := (q.plan i).base + i.width*b
        x ∈ Set.Ioo (q.plan i).I.1 (q.plan i).I.2 →
        q.valid i x i.last ∧ ∀ l, j ≤ l → l < i.last →
          q.valid i x (l+1) → |q.measuredShift i b (l+1)| ≤ 2*R+1 →
          q.valid i x l ∧
          q.ScopedAdjacent φ W d B s m mesh scope align i x l C a J ∧
          RealAxis.Resets φ (Seed.copy W 0) (q.vertex φ (Seed.copy W 0) i x l)
            (q.vertex φ (Seed.copy W 0) i x (l+1)) (scale l) C q.rate

def WindowPairs (R σ : ℝ) : Prop :=
  ∃ (A δ ρ κ C r w : ℝ) (J : ℕ), 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧ 0 < C ∧ 0 < r ∧
      20*r ≤ 1 ∧ Ladder.price (2*J) ≤ w ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.ScopedStep φ W d B s m mesh align scope p z j A δ ρ κ C r σ w J

structure WindowTests : Prop where
  size : 0 < q.L
  rate : 0 < q.rate
  small : 20*q.rate ≤ 1
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  shooting : ∃ b : MassBox φ, ∀ᶠ i in Cutoff.approach u,
    b.Initial i → Nonempty ((q.plan i).History b (Seed.copy W 0) i)
  last : q.LastRecord d u
  basis : m.ReadyBasis φ (q.L+1) B
  high : 103 < m.H
  single : q.SinglePath u
  short : q.SpatialTests φ W u d B s m mesh
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ (scope : Alarm.Course (Space Ω) m → Prop) (M : ℝ), 1 ≤ M ∧ 8*(10*s.setup.δ)*M < 1/100 ∧
      q.Sampled φ W u s m B R scope ∧ Alarm.CloudPaths W φ m (q.L+1) B scope M ∧
      q.WindowSteps φ W d B s m mesh align u scope R ∧
      q.WindowPairs φ W d B s m mesh align u scope R σ

variable {q φ W d B s m mesh align u}
  (h : q.WindowTests φ W d B s m mesh align u)

namespace WindowTests

theorem family (h : q.WindowTests φ W d B s m mesh align u) : Nonempty (Alarm.Family m) := by
  obtain ⟨_,_,test⟩ := h.tests
  obtain ⟨_,_,_,_,_,a,_⟩ := test 1 zero_lt_one
  exact a.family

theorem profiles (h : q.WindowTests φ W d B s m mesh align u) :
    m.Profiles := h.family.elim fun f => f.profiles

include h in
theorem track (hT : TalentiSharpSobolev4) :
    q.TrackData φ W d B s m mesh align u := by
  refine ⟨h.size,h.rate,h.small,h.massRate,h.power,h.upper,h.shooting,h.last,?_⟩
  obtain ⟨_,_,test⟩ := h.tests
  intro R hR
  obtain ⟨scope,M,hm,hM,_,hd,⟨C,a,J,hC,hJ,steps⟩,_⟩ := test R hR
  obtain ⟨T,ht⟩ := hd.uniform hT h.high hm hM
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

include h in
theorem continuation (hB : 0 < B) (hT : TalentiSharpSobolev4) :
    q.Continuation φ (Seed.copy W 0) u :=
  (h.track hT).continuation hB h.profiles h.basis.normalized h.single

end WindowTests
end Critical.Trajectory.Chart
