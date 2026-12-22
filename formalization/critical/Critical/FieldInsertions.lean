import Critical.MaskedStages
import Critical.ModeSelection
import Critical.RecordProjection

/-! Masked insertions start at the actual physical operator on both
types of cutoff. No measurable spectral decomposition is input. -/
noncomputable section
namespace Critical
open PAM4D FixedMass Readout MeasureTheory Filter Modes
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

namespace TerminalSpectrum

def Layers (i : Cutoff) (c N C β : ℝ) :=
  Insertions (normalProduct P : Measure (Ω × ℝ))
    (fun x => fixedMassOperator 1 i.strength i.ε (c-1) (Resampling.field φ W i x))
      N C β

variable {φ W} {i : Cutoff} {c N C β : ℝ}

def Layers.stages (h : Layers φ W i c N C β) (s : Selection φ W i) :
    Stages c N C β s :=
  Insertions.chain h (fun x => (s.basis x.1).u)
    (fun x j => (s.basis x.1).t j + c - coupling i.strength i.ε * x.2)
    (fun x => (s.basis x.1).mem) (fun x => (s.basis x.1).shift c x.2)

end TerminalSpectrum

namespace Record.Point
variable {N L : ℝ} (p : Record.Point N L)

def Layers (C β : ℝ) :=
  Insertions (normalProduct P : Measure (Ω × ℝ))
    (shifted (p.sample φ W).A p.g) N C β

variable {φ W p} {C β : ℝ}

def Layers.stages (h : p.Layers φ W C β) : p.Stages φ W C β := by
  let d := p.sample φ W
  exact Insertions.chain h (fun x => d.basis x.1)
    (fun x j => d.energy x.1 j - p.g*x.2) (fun x => d.mem x.1)
    (fun x j => shifted_eig p.g x _ (d.eig x.1 j))

end Record.Point
end Critical
