import Critical.AnnulusFreeCrudeBad
import Critical.AnnulusFreeTrialEntry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialBadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Atom" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator
open Even Board Tangent.Match
variable {x e : State} {r H θ : ℝ} {E F : Set (ℕ → Ω)}

variable [StandardBorelSpace Ω] [Nonempty Ω]

open Lifts (MatrixData)

theorem Board.trial_bad (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) (K : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : Tangent.Match.Velocity MatrixData) {i : ℕ} (hi : i ≤ Tangent.Radii.count N A θ) {E F : Set (ℕ → Ω)},
        (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) →
        (ν₀).real F ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) →
        let r := Tangent.Radii.radius N A θ 0
        let v := forward r w.2.1.2.1 X
        let l := Board.level s N θ i
        ∀ p : Atom, Capped ((ν₀).restrict (E ∪ F)) 128
          ((s.scheduled d.fit d.small hi).blockEntry d.room.self_of_nhds r X (d.U hi X l) p) ‖v‖ := by
  obtain ⟨T,ht⟩ := eventually_atTop.1 ((account W φ m B).and
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3*sandwichPrice β))))
  filter_upwards [Board.charged_moment W φ m B hh,eventually_ge_atTop T,
    eventually_ge_atTop (1:ℝ)] with N hm hn hN
  intro A θ M s w d hs hx X i hi E F hE hF r v l p
  obtain ⟨ha,hc⟩ := ht A (hn.trans d.fit.low)
  have hv : ‖v‖ ≤ Real.exp (13*A)*‖v‖ := le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp_iff.mpr (by have := s.pos; positivity))
  have hhigh := hm d hs hx X hv
  let y := s.scheduled d.fit d.small hi
  have hl : l ≤ s.grid.k := y.bound
  exact crude_tail (hN.trans d.fit.low) (norm_nonneg v) hc hE hF
      (y.trial_moment X d.room.self_of_nhds _ (ha s)
        (hhigh.2.1 l hl) (hhigh.2.2 hi l hl) p)

end Gauge
end Critical.Shield.Method.Vary
