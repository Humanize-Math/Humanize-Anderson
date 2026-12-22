import Critical.AnnulusFreeCrudeTail
import Critical.AnnulusFreeCrudeEntry
import Critical.AnnulusFreeHigher
import Critical.TangentDuoSpinHigh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeBadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Board.crude_bad (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) (K : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {x : State}
      (d : Board s (-A,x,0) N θ M), 0 < x.2.1 → ‖x.2.1‖ ≤ 1 →
      ∀ (e : State) {i : ℕ} (hi : i ≤ Tangent.Radii.count N A θ) {E F : Set (ℕ → Ω)},
        (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) →
        (ν₀).real F ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) →
        let r := Tangent.Radii.radius N A θ 0
        let X := readingVelocity r x.2.1 e
        let l := Board.level s N θ i
        ∀ p : Atom, Capped ((ν₀).restrict (E ∪ F)) 128
          ((s.scheduled d.fit d.small hi).blockEntry d.room.self_of_nhds r X (d.U hi X l) p) ‖e‖ := by
  obtain ⟨T,ht⟩ := eventually_atTop.1 ((account W φ m B).and
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3*sandwichPrice β))))
  filter_upwards [Board.charged_moment W φ m B hh,eventually_ge_atTop T,
    eventually_ge_atTop (1:ℝ)] with N hm hn hN
  intro A θ M s x d hg hx e i hi E F hE hF r X l p
  obtain ⟨ha,hc⟩ := ht A (hn.trans d.fit.low)
  have hr : 0 < r := d.fit.pos (Nat.zero_le _)
  have hv : ‖forward r x.2.1 X‖ ≤ Real.exp (13*A)*‖e‖ := by
    unfold X
    rw [reading_speed hr hg e]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by have := s.pos; positivity))
  have hs : A/2 ≤ -(-A) := by linarith only [s.pos]
  have hhigh := hm d hs hx X hv
  let y := s.scheduled d.fit d.small hi
  have hl : l ≤ s.grid.k := y.bound
  exact crude_tail (hN.trans d.fit.low) (norm_nonneg e) hc hE hF
      (y.reading_moment d.room.self_of_nhds hr hg e _ (ha s)
        (hhigh.2.1 l hl) (hhigh.2.2 hi l hl) p)

theorem FlatBoard.crude_bad (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) (K : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      0 < x.2.1 → ‖x.2.1‖ ≤ 1 → ∀ (e : State) (i : ℕ) {E F : Set (ℕ → Ω)},
        (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) →
        (ν₀).real F ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) →
        let r := Tangent.Radii.radius A A θ 0
        let X := readingVelocity r x.2.1 e
        ∀ p : Atom, Capped ((ν₀).restrict (E ∪ F)) 128
          ((s.flat_shot b.grid i).blockEntry h r X (b.spinU i X) p) ‖e‖ := by
  filter_upwards [FlatBoard.spin_high W φ m B hh,account W φ m B,
    eventually_ge_atTop (1:ℝ),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*sandwichPrice β))] with A hm ha hA hc
  intro s x h θ D₀ b hg hx e i E F hE hF r X p
  have hr : 0 < r := b.grid.fit.pos (Nat.zero_le _)
  have hv : ‖forward r x.2.1 X‖ ≤ Real.exp (7*A)*‖e‖ := by
    unfold X
    rw [reading_speed hr hg e]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by have := s.pos; positivity))
  have hf : forward r x.2.1 X ≠ 0 → |Shot.factor A r x.2.1 X| ≤ ‖e‖ := by
    intro he
    rw [abs_of_pos (Shot.factor_pos A r x.2.1 X),Shot.factor,if_neg he]
    apply max_le
    · change |(0:ℝ)| ≤ _
      rw [abs_zero]
      exact norm_nonneg _
    · unfold X
      rw [reading_speed hr hg e]
      exact div_le_self (norm_nonneg _) (Real.one_le_exp_iff.mpr (by have := s.pos; positivity))
  have hhigh := hm b (X:=X) (norm_nonneg e) hx hv hf i
  exact crude_tail hA (norm_nonneg e) hc hE hF
    ((s.flat_shot b.grid i).reading_moment h hr hg e _ (ha s) hhigh.tangent hhigh.motion p)

end Gauge
end Critical.Shield.Method.Vary
