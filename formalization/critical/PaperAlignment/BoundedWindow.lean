import PaperAlignment.BoundedLocal
import Critical.PaperTheorem
import FixedMass.Talenti

/-! The extraction, centering and identification in H^(-16) now use the
normalized bounded Lipschitz distance throughout the finite-cutoff criterion. -/
noncomputable section
namespace Critical.Paper.BL
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance boundedWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

open Trajectory Trajectory.Chart Trajectory.FirstContact

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)} {u : ℝ}

private theorem from_observations (h : FixedObservationFamily φ W u) :
    Theorem11 φ W u := by
  letI := levyProkhorov_complete Fourier
  have hu := h.uniform
  obtain ⟨ρ,_,hh⟩ := h
  obtain ⟨β,p,hp,_⟩ := hh.exists
  let V := Seed.copy W 0
  let S := Trajectory.scheme (p.model φ V) φ V u
  obtain ⟨l⟩ := hp.estimates
  obtain ⟨ν,hν⟩ := transfer φ V S l
  have result : Theorem11 φ V u := by
    refine ⟨ν,hν,fun t ht => ?_⟩
    rcases lt_or_ge t 16 with h₁ | h₁
    · obtain ⟨f⟩ := hu.orders t ht h₁
      exact improve_order φ V lawHomeo hν h₁
        (((f.bands hν).estimates ht ScaledLP.BL).fourierTails ht h₁)
    · exact lower_order φ V hν h₁
  exact result.change_noise W

theorem exact_window (φ : UnitTorusMollifier)
    {Y : Type*} [MeasurableSpace Y] {Q : ProbabilityMeasure Y}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)) (u : ℝ) :
    Theorem11 φ W u := by
  obtain ⟨P,⟨V⟩⟩ := countable_white_noise W
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hw := Trajectory.Chart.motion_complete φ V hT
  exact (from_observations ((hw.selected (u:=u) hT).observations hT)).change_noise W

#print axioms exact_window
end Critical.Paper.BL
