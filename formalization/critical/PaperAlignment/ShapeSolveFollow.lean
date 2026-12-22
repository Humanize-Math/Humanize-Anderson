import PaperAlignment.ShapeSolveAdmissible
import PaperAlignment.ShapeChordLinear
import Critical.AnnulusPointActive

/-! No direct motion is inserted between these two recorded faces.
The initial direction can include an arbitrary shape source. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeSolvePropagationOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 120000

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
namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
variable (h : s.Room w)

theorem shape_mask_change (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D U : Op) (r : ℝ) :
    h.maskRate j z v (D+r • U) =
      h.maskRate j z v D + r • h.maskRate j z 0 U := by
  simpa only [smul_zero,add_zero] using h.mask_shift hj z v 0 D U r

theorem shape_effect (hj : j < s.grid.k) (z : ℕ → Ω) (U : ℕ → (ℕ → Ω) → Op) :
    Shot.effect h 0 U j z = h.maskRate j z 0 (U j z) := by
  have hh := h.shape_mask_change hj z 0 (h.jet 0 s.surface j z) (U j z) 1
  simp only [one_smul] at hh
  unfold Shot.effect Shot.signal
  rw [hh,add_sub_cancel_left]

theorem shape_follows {i k : ℕ} (hk : k ≤ s.grid.k)
    {U : ℕ → (ℕ → Ω) → Op} (hp : Shot.Propagates h 0 U i k)
    (v : Input) (D : (ℕ → Ω) → Op) (r : ℝ) :
    ∀ᵐ z ∂((ν₀).restrict (h.safe k)),
      h.Follows z v (fun l => h.velocity v z (D z) l + r • U l z) i k := by
  have ht := ae_all_iff.mpr (fun l : ℕ => ae_all_iff.mpr (hp l))
  filter_upwards [ht] with z hz
  intro l hl
  have he := (Finset.mem_Ico.mp hl).2.trans_le hk
  dsimp only
  rw [Room.velocity,hz l hl,h.shape_effect he,h.shape_mask_change he,map_add,map_smul,
    smul_add,add_add_add_comm]

end Room
end Gauge
end Critical.Shield.Method.Vary
end
