import PaperAlignment.FormUnitRatio

/-! Simultaneous weak limits and weighted bound for all preceding levels, in moving observation units. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance historySourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}

variable [ζ₀ : PrefixWidth]



variable {v : ℕ → Visit (supply P) (CourseRange W φ m L B)} {X : ℕ → Set (Space Ω)}
  {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)} {zero : Bool}


open Critical.Form.Units
variable {b : ThermalChoice W φ v H p X} {a : b.Spatial} {z : ℕ → ℕ → Ω}

structure MovingHistory (b : ThermalChoice W φ v H p X) (a : b.Spatial) (z : ℕ → ℕ → Ω)
    (ι : ℕ → ℕ) (s : Ratio) : Prop where
  size : ‖s.profile b‖^2 ≤ 2*p*Alarm.variance b.M
  vanishes : b.profile = 0 → s.profile b = 0
  position : Tendsto (fun n => (b.records (a.ξ (ι n))).p.x) atTop (𝓝 b.x)
  radius : ∀ d, Tendsto (fun n => (b.records (a.ξ (ι n))).relative d/s.r n)
    atTop (𝓝 (s.η b d))
  incoming : ∀ d f g, Tendsto (fun n =>
    ⟪f,Critical.Form.Units.inverse (s.positive n)
      (incomingInverse (b.records (a.ξ (ι n))) (restore W (z (a.ξ (ι n)))) d) g⟫_ℝ) atTop
      (𝓝 ⟪f,Critical.Form.Units.inverse s.pos (b.selected.operators.x.R d) g⟫_ℝ)
  outgoing : ∀ d f g, Tendsto (fun n =>
    ⟪f,Critical.Form.Units.inverse (s.positive n)
      (outgoingInverse (b.records (a.ξ (ι n))) (restore W (z (a.ξ (ι n)))) d) g⟫_ℝ) atTop
      (𝓝 ⟪f,Critical.Form.Units.inverse s.pos (b.selected.operators.both.Rpost d) g⟫_ℝ)
  potential : ∀ d, Weak (fun n => transported (s.positive n)
      ((b.records (a.ξ (ι n))).observedAt d ζ₀.pos (restore W (z (a.ξ (ι n))))))
    (transported s.pos (b.selected.operators.T d))
  marked : ∀ d f g, Tendsto (fun n =>
    ⟪applied (b.records (a.ξ (ι n))) d ζ₀.pos (Critical.Form.Units.testing (s.positive n) f)
        (restore W (z (a.ξ (ι n)))),
      applied (b.records (a.ξ (ι n))) d ζ₀.pos (Critical.Form.Units.testing (s.positive n) g)
        (restore W (z (a.ξ (ι n))))⟫_ℝ) atTop (𝓝 ⟪f,conjugate s.pos (a.D d) g⟫_ℝ)
  scalar : ∀ f g, Tendsto (fun d => ⟪f,conjugate s.pos (a.D d) g⟫_ℝ) atTop
    (𝓝 (Mark.scalarJ b.x b.M*⟪f,g⟫_ℝ))
  error : Weighted.PaperError (fun j => transported s.pos (b.selected.operators.T j))
    (s.profile b) (fun j => ζ₀.σ * (s.η b j)^2) (s.η b)

theorem SourceLimits.history (l : SourceLimits b a z) {ι : ℕ → ℕ} (hi : StrictMono ι)
    (s : Ratio) : MovingHistory b a z ι s := by
  let h := hi.tendsto_atTop
  have ht := a.mono.tendsto_atTop.comp h
  refine ⟨s.norm b,s.profile_zero,b.clock.center.comp (b.selected.mono.tendsto_atTop.comp ht),
    fun d => ((b.selected.radius d).comp ht).div s.limit s.pos.ne',?_,?_,?_,?_,
    scalar_limit s.pos _ l.scalar,s.uniform b⟩
  · intro d
    exact inverse_limit s.pos s.positive s.limit (fun f g => (l.incoming d f g).comp h)
  · intro d
    exact inverse_limit s.pos s.positive s.limit (fun f g => (l.outgoing d f g).comp h)
  · intro d
    exact potential_limit s.pos s.positive s.limit (fun f g => (l.potential d f g).comp h)
  · intro d
    exact gram_limit (w := fun n => b.records (a.ξ (ι n)))
      (z := fun n => restore W (z (a.ξ (ι n)))) d ζ₀.pos s.pos s.positive s.limit
      (fun f g => (l.marked d f g).comp h)

end Critical.Shield.Alarm.Selection
