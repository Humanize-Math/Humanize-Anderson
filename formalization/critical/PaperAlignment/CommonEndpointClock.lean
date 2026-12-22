import PaperAlignment.CommonEndpointTrack

/-! Continuity of the clock at both faces from the interior variance floor.
Both endpoint derivatives may be one-sided. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointClockFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}

open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal

open TwoLoop.Physical
variable {x₀ : State}

variable {ε θ E : ℝ} {v : PaperField r N n η}
variable {a b : ℝ} {γ : ℝ → StripPoint}

open TwoLoop.Return

theorem ClosedPowerRegular.clock (hc : ClosedPowerRegular W φ m B J R N ε)
    (hw : PowerWindow W φ m B J R N ε) (hn : 0 < N) (s : Gauge W φ m B A)
    (he : ⌊A⌋₊ = n) (ha : N ≤ A)
    (hs : ∀ t ∈ Icc a b, ClosedPowerSite W φ m B J R N L A η ε n x₀ (γ t))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ (direction (v.velocity (γ t))) (Icc a b) t) :
    ContinuousOn ((fun u => s.frozenClock N u x₀) ∘ (fromPaper ∘ γ)) (Icc a b) := by
  by_cases hab : a < b
  · obtain ⟨hv,hm⟩ := hc s he ha L η x₀
    have hg : ContinuousOn γ (Icc a b) := fun u hu => (hd u hu).continuousWithinAt
    intro t ht
    have hp : 0 < s.frozenVar N (fromPaper (γ t)) x₀ :=
      lt_of_lt_of_le (by positivity) (hc.bounds hw s he ha hs hd hab t ht).2
    let Q (x : ℝ) := s.frozenMatrix N (fromPaper (γ x)) x₀
    have he' : ContinuousWithinAt Q (Icc a b) t :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        (hm i j).comp hg hs t ht
    have hd' : Continuous (fun H : KineticMatrix => H.det) := continuous_id.matrix_det
    exact ((hd'.continuousAt.comp_continuousWithinAt he').sqrt).div
      (continuousWithinAt_const.mul (hv.comp hg hs t ht)) (mul_ne_zero d₀_range.1.ne' hp.ne')
  · have hh : (Icc a b).Subsingleton := by
      intro x hx y hy
      exact le_antisymm (hx.2.trans ((le_of_not_gt hab).trans hy.1))
        (hy.2.trans ((le_of_not_gt hab).trans hx.1))
    exact hh.continuousOn _

def ClosedPowerTrack (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N η ε : ℝ) (n : ℕ)
    (r : Rules) (v : PaperField r N n η) : Prop :=
  ∀ {A} (s : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → ∀ L x₀,
    ∀ {a b : ℝ} (γ : ℝ → StripPoint),
    (∀ t ∈ Icc a b, ClosedPowerSite W φ m B J R N L A η ε n x₀ (γ t)) →
    (∀ t ∈ Icc a b, HasDerivWithinAt γ (direction (v.velocity (γ t))) (Icc a b) t) →
    let bound := ENNReal.ofReal (fieldCost 1280 N (1/24000)*(b-a))
    let check := fun F : Input → ℝ =>
      ContinuousOn (F ∘ (fromPaper ∘ γ)) (Icc a b) ∧
      eVariationOn (F ∘ (fromPaper ∘ γ)) (Icc a b) ≤ bound
    check (fun u => s.frozenClock N u x₀) ∧
      ∀ i j, check (fun u => s.frozenMatrix N u x₀ i j)

theorem PowerTrack.closed (hv : PowerTrack W φ m B J R N η ε n r v)
    (hc : ClosedPowerRegular W φ m B J R N ε)
    (hw : PowerWindow W φ m B J R N ε) (hn : 0 < N) :
    ClosedPowerTrack W φ m B J R N η ε n r v := by
  intro A s he ha L x₀ a b γ hs hd bound check
  have hp : 0 ≤ fieldCost 1280 N (1/24000) := by unfold fieldCost; positivity
  obtain ⟨hf,hm⟩ := hv s he ha L x₀
  have hh := hc.clock hw hn s he ha hs hd
  refine ⟨⟨hh,closed_power_variation hp hf hs hd hh⟩,?_⟩
  intro i j
  have hg : ContinuousOn γ (Icc a b) := fun u hu => (hd u hu).continuousWithinAt
  have hm' := ((hc s he ha L η x₀).2 i j).comp hg hs
  exact ⟨hm',closed_power_variation hp (hm i j) hs hd hm'⟩

#print axioms PowerTrack.closed

end Critical.Shield.Method.Vary
