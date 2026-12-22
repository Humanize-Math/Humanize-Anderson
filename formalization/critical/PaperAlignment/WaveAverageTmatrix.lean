import PaperAlignment.WaveAverageQtransfer

/-! Reconstruction from the ten exact diagonal means. Each selected
mode returns its own mean gap after reconstruction. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000

theorem coord_reconstruct (d : Grid 4 → ℝ) {l : Grid 4} (hl : l ∈ directions) :
    coord (reconstruct d) l = d l := by
  have hp := Real.pi_pos
  rcases Finset.mem_union.mp hl with ha|ha
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    rw [one_axis]
    simp only [reconstruct,Matrix.of_apply,if_true]
    field_simp <;> ring
  obtain ⟨⟨i,j⟩,h,rfl⟩ := Finset.mem_image.mp ha
  have hn : i ≠ j := (Finset.mem_filter.mp h).2
  rw [two_axes _ i j hn,reconstruct_symmetric d j i]
  simp only [reconstruct,Matrix.of_apply,if_true,if_neg hn]
  field_simp
  ring

end Critical.Waves

namespace Critical.Shield.Reset.Reference
open PAM4D FixedMass MeasureTheory Waves Readout Trajectory.FirstContact
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {y : Contact (Space Ω) β}
  (v : Reference y) (Q : ProbabilityMeasure (Space Ω))

def fixedTensor : Waves.Four :=
  reconstruct (fun p => ∫ ω, v.diagGap p ω ∂(Q : Measure (Space Ω)))

theorem fixed_symmetric (i l : Fin 4) : v.fixedTensor Q i l = v.fixedTensor Q l i :=
  reconstruct_symmetric _ i l

theorem fixed_coord {l : Grid 4} (hl : l ∈ directions) :
    coord (v.fixedTensor Q) l = ∫ ω, v.diagGap l ω ∂(Q : Measure (Space Ω)) :=
  coord_reconstruct _ hl

end Critical.Shield.Reset.Reference
end