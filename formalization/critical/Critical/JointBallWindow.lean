import Critical.JointBallLines

/-! No chosen bound on the number of active layers, no joint
probability of a list of alarms, and no global occupied-volume
assumption are needed for the two-path test. -/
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

def BallSteps (R : ℝ) : Prop :=
  ∃ (C a κ₀ γ : ℝ) (f : ℕ), 7 ≤ C ∧ 0 < κ₀ ∧ 0 < γ ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (q.plan i).Ready →
      ∀ b : ℝ, |b| ≤ R →
        let x := (q.plan i).base + i.width*b
        x ∈ Set.Ioo (q.plan i).I.1 (q.plan i).I.2 →
        q.valid i x i.last ∧ ∀ l, j ≤ l → l < i.last →
          q.valid i x (l+1) → |q.measuredShift i b (l+1)| ≤ 2*R+1 →
          q.valid i x l ∧
          q.BallAdjacent φ W d B s m mesh scope align i x l C a κ₀ γ f ∧
          RealAxis.Resets φ (Seed.copy W 0) (q.vertex φ (Seed.copy W 0) i x l)
            (q.vertex φ (Seed.copy W 0) i x (l+1)) (scale l) C q.rate

def BallPairs (R σ : ℝ) : Prop :=
  ∃ (A δ ρ κ C r w κ₀ γ : ℝ) (f : ℕ), 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧ 0 < C ∧ 0 < r ∧
      20*r ≤ 1 ∧ 0 < κ₀ ∧ 0 < γ ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.BallStep φ W d B s m mesh scope align p z j A δ ρ κ C r σ w κ₀ γ f

structure BallTests : Prop where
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
      q.BallSteps φ W d B s m mesh align u scope R ∧
      q.BallPairs φ W d B s m mesh align u scope R σ

variable {q φ W d B s m mesh align u}

theorem BallTests.packed (h : q.BallTests φ W d B s m mesh align u)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) :
    q.PackedTests φ W d B s m mesh align u := by
  obtain ⟨σ,hσ,hp⟩ := h.tests
  refine ⟨h.size,h.rate,h.small,h.massRate,h.power,h.upper,h.shooting,h.last,h.basis,h.high,
    h.single,h.short,σ,hσ,?_⟩
  intro R hR
  obtain ⟨scope,M,hm,hM,sp,ha,hsteps,hpairs⟩ := hp R hR
  have ht := (ha.induction hT h.high hm hM).uniform
  have prof : m.Profiles := ha.family.elim fun f => f.profiles
  refine ⟨scope,M,hm,hM,sp,ha,?_,?_⟩
  · obtain ⟨C,a,κ₀,γ,f,hC,hκ,hγ,steps⟩ := hsteps
    obtain ⟨J,hJ⟩ := q.ball_estimate φ W d B s m scope hB prof ha.origin ht hκ hγ
    obtain ⟨k,hk⟩ := eventually_atTop.mp (scale_tendsto.eventually (hJ f))
    refine ⟨C,max a (Ladder.price (2*J)),J,f,hC,le_max_right _ _,?_⟩
    filter_upwards [steps,eventually_ge_atTop k,scale_tendsto.eventually
      (eventually_ge_atTop (1:ℝ))] with j hj hkj hs
    filter_upwards [hj] with i hi
    intro hready b hb x hx
    obtain ⟨hf,hu⟩ := hi hready b hb hx
    refine ⟨hf,?_⟩
    intro l hjl hli hl hv
    obtain ⟨h₁,h₂,h₃⟩ := hu l hjl hli hl hv
    have hkl := hkj.trans hjl
    exact ⟨h₁,h₂.packed (hk l hkl) (hk (l+1) (hkl.trans (Nat.le_succ l)))
      (hs.trans (scale_mono hjl)),h₃⟩
  · obtain ⟨A,δ,ρ,κ,C,r,w,κ₀,γ,f,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hκ₀,hγ,hh⟩ := hpairs
    obtain ⟨J,hJ⟩ := q.ball_estimate φ W d B s m scope hB prof ha.origin ht hκ₀ hγ
    obtain ⟨k,hk⟩ := eventually_atTop.mp (scale_tendsto.eventually (hJ f))
    refine ⟨A,δ,ρ,κ,C,r,max w (Ladder.price (2*J)),J,f,hA,hδ,hρ,hρ',hκ,hC,hr,hs,le_max_right _ _,?_⟩
    filter_upwards [hh,eventually_ge_atTop k,scale_tendsto.eventually
      (eventually_ge_atTop (1:ℝ))] with j hj hkj hs'
    filter_upwards [hj] with t hp'
    intro a a' ha ha'
    exact (hp' a a' ha ha').packed (hk j hkj) (hk (j+1) (hkj.trans (Nat.le_succ j))) hs'

end Critical.Trajectory.Chart
