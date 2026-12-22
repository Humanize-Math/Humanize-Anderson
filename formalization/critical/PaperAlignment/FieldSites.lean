import PaperAlignment.FieldLaw
import PaperAlignment.SpeedPaper

/-! The cutoff in the smooth extension excludes no admissible sites. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fieldSitesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Site.paper (h : Site W φ m B J R N L n w) (hn : 0 < N) :
    PaperSite W φ m B J R N L (1 / Real.sqrt (2*N)) n (Trajectory.toPaper w) := by
  obtain ⟨_,_,hh⟩ := h.gauge
  have ht := hn.trans_le h.bottom
  have hu := Real.sqrt_le_sqrt (h.top.trans h.short)
  have he := hh.valid.strength.1
  have hg := pos_of_mul_pos_left (Real.pi_pos.trans_le he) (Real.sqrt_nonneg _)
  unfold PaperSite
  rw [Trajectory.fromPaper_toPaper hg]
  refine ⟨h,(div_le_iff₀ (by positivity)).mpr ?_,sq_pos_of_pos hg⟩
  exact (by linarith only [Real.two_le_pi] : (1:ℝ) ≤ Real.pi).trans
    (he.trans (mul_le_mul_of_nonneg_left hu hg.le))

theorem paperSite_iff {p : StripPoint} (hn : 0 < N) :
    PaperSite W φ m B J R N L (1 / Real.sqrt (2*N)) n p ↔
      p ∈ Trajectory.toPaper '' {w | Site W φ m B J R N L n w} := by
  constructor
  · intro h
    exact ⟨fromPaper p,h.1,Trajectory.toPaper_fromPaper h.2.2⟩
  rintro ⟨w,hw,rfl⟩
  exact Site.paper hw hn

end Critical.Shield.Method.Vary
