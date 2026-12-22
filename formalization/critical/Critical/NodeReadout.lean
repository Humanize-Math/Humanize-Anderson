import Critical.NodeRecorded
import Critical.NodeAvailable
import Critical.JointReading

/-! The full local readout theorem for the physical layered model. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 180000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)




variable (r : Mesh q.setup (scale j) (micro (L+1) B p.i))

def recordedValue (hn : 0 < (⌊p.i.length⌋₊:ℝ)) :=
  m.rawReading W φ p.i r B p.c p.kinetic (Readout.reference p) hn d.s j

theorem read (h : Available W φ d q m p B) (hv : RecordValid d q p)
    (ha : RecordBound W φ d q m p B) :
    ∃ a : p.Layers φ (Seed.copy W 0) (d.linked q).C (d.linked q).s.β,
      Nonempty (LocalReading (d.linked q) p a
        (recordedValue W φ d q m p r h.layers.1.good.2.1.1)) := by
  let hf := h.aux hv
  let hs := h.range.grid.fits
  let a := recordedLayers W φ d q m p h.layers hv ha hf hs r
  obtain ⟨b,_⟩ := read_prefix W φ d q m p h.layers hv ha hf hs r h.separated
  refine ⟨a,⟨b.finish ⟨?_,?_⟩⟩⟩
  · rfl
  · intro u hu v hv' k _ hk
    exact masked_record W φ d q m p h.layers hv ha hf hs r h.basis h.range u hu v hv' k hk

end Critical.Shield.Method
