import PaperAlignment.FixedPoint
import PaperAlignment.FixedJoint
import PaperAlignment.DecayStrips
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedStripsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open RealAxis (Controlled)

open Trajectory.Chart (fieldCost)
open scoped ENNReal

variable [StandardBorelSpace Ω] [Nonempty Ω]

def ReferenceFields (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B α : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∃ (r : Rules) (C θ K M : ℝ), 0 < M ∧
    0 < θ ∧ θ ≤ 1/5000 ∧ r.δ ≤ 1/400 ∧ 0 ≤ K ∧
    ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      DecayOnStrip W φ m B J R N C θ M r ∧
      ReferencePointTests W φ m B J R N C θ M Z K α r ∧
      Gauge.PatchTests W φ m B J R N r ∧
      Gauge.FixedTests W φ m B J R N r ∧
      ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
      ∃ v : PaperField r N n (1/Real.sqrt (2*N)), StripEstimates W φ m B J R α C θ K Z N n r v ∧
        ReferenceTrack W φ m B J R N (1/Real.sqrt (2*N)) n r v

theorem referenceFields (h : Trajectory.Chart.ReferenceJoint φ W m B α) (hb : β ≤ 1) :
    ReferenceFields W φ m B α := by
  refine h.mono fun R hR => hR.mono ?_
  rintro J ⟨r,C,θ,M,hM₀,hθ,hθ',hδ,⟨K,hK,hlaw⟩,hN⟩
  refine ⟨r,C,θ,K,M,hM₀,hθ,hθ',hδ,hK,?_⟩
  obtain ⟨Z₀,hM⟩ := eventually_atTop.mp hN
  filter_upwards [hlaw,eventually_ge_atTop Z₀,eventually_ge_atTop (64:ℝ)] with Z hz hm h₆₄
  intro N hn
  have hn' := h₆₄.trans hn.1
  have hp : 0 < N := by linarith
  obtain ⟨_,hdec,hg,hd,hfixed,href,hs,hv⟩ := hM N (hm.trans hn.1)
  refine ⟨hdec,hdec.reference_points hg (hz N hn) href,href,hfixed,?_⟩
  intro n ha ht
  obtain ⟨v⟩ := hv n ha (1/Real.sqrt (2*N)) (by positivity)
  exact ⟨v,⟨fun _ _ h => hs.anchor v ht h (hg.covers _ h.1.range) hb hn',
    fun s he hA => hg.paper v s he hA,fun _ hl hu => (hz N hn).paper hK v hl hu ha ht,
    DiagonalTest.calibrated hd.scalar v,fun i j hij => DiagonalTest.calibrated (hd.entries i j hij) v⟩,href.track hg v⟩

end Critical.Shield.Method.Vary
