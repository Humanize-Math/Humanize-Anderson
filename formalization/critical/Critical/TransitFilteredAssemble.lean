import Critical.TransitFilteredDifference
import Critical.TransitFilteredInputs
import Critical.TransitSparseUpgrade

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredAssembleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
local notation "k₀" => junction s x y

def bridge (z : ℕ → Ω) :=
  smooth (a₀) (b₀) z - ((a₀).b.V z - s.potentialAt k₀ w z) * (a₀).G z

def leftLeg (z : ℕ → Ω) (l : ℕ) :=
  if l < k₀ then bridge p r h z else smooth (a₀) (b₀) z

def rightLeg (z : ℕ → Ω) (l : ℕ) :=
  if l < k₀ then pull (a₀) (b₀) z else bridge p r h z

private theorem updates {i j : ℕ} (hi : i ≤ j) (z : ℕ → Ω) :
    s.potentialAt j w z - s.potentialAt i w z =
      ∑ l ∈ Finset.Ico i j, s.update l (h.mask l z) := by
  rw [← Finset.sum_Ico_sub (fun k => s.potentialAt k w z) hi]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.evolve,add_sub_cancel_left]

theorem bridge_apply (z : ℕ → Ω) (f : UnitTorusL2) :
    bridge p r h z f = suffix p r h z f := rfl

theorem telescope (hi : i₀ ≤ j₀) (z : ℕ → Ω) (v : State) (V : UnitTorusOperator) :
    let T := sandwich (b₀) z v V
    sandwich (a₀) z v V = pure (a₀) (b₀) z T + ∑ l ∈ Finset.Ico (i₀) (j₀),
      pairCost (a₀) (b₀) z T (leftLeg p r h z l) (rightLeg p r h z l)
        (s.update l (h.mask l z)) := by
  intro T
  have he : (a₀).b.ref.D = (b₀).b.ref.D :=
    (h.kinetic_stage _).trans (h.kinetic_stage _).symm
  let U l := s.update l (h.mask l z)
  have hu (l : ℕ) (f g : UnitTorusL2) : ⟪U l f,g⟫_ℂ = ⟪f,U l g⟫_ℂ := by
    have hm : Screen.Mask (Screen.multiplication (h.mask l z)) :=
      Screen.multiplication_mask _ (m.range W s.grid h.symbol ⌊A⌋₊ l (h.stage l) (restore W z))
    exact hm.correction_symmetric q.setup.M (s.grid.t (l+1)) (blur s l) f g
  have h₁ := junction_lower s hi
  have h₂ := junction_upper s x y
  let H := bridge p r h z
  have hR := column_difference (a₀) (b₀) z T H (pull (a₀) (b₀) z)
    (s:=Finset.Ico i₀ k₀) U (fun l _ => hu l) (by
      intro f
      unfold U
      rw [← updates h h₁ z,split_pull p r h,fragment,h.potential (i₀)]
      rfl)
  have hL := column_difference (a₀) (b₀) z T (smooth (a₀) (b₀) z) H
    (s:=Finset.Ico k₀ j₀) U (fun l _ => hu l) (by
      intro f
      unfold U
      rw [← updates h h₂ z,h.potential (j₀)]
      rfl)
  rw [on_pull (a₀) (b₀) z he,hR,hL,add_assoc,add_comm
    (∑ l ∈ Finset.Ico k₀ j₀, _), ← Finset.sum_Ico_consecutive _ h₁ h₂]
  refine congrArg (fun P => pure (a₀) (b₀) z T + P) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [leftLeg,rightLeg,if_pos (Finset.mem_Ico.mp hl).2,if_pos (Finset.mem_Ico.mp hl).2]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [leftLeg,rightLeg,if_neg (not_lt.mpr (Finset.mem_Ico.mp hl).1),
      if_neg (not_lt.mpr (Finset.mem_Ico.mp hl).1)]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
