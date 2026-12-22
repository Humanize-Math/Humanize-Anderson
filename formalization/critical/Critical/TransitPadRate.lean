import Critical.TransitPadCoordinates
import Critical.AnnulusRawGrid
import Critical.AnnulusFourthGrid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPadRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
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
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance transitPadRateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance transitPadRateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local


theorem coord_rate {n i : ℕ} (u : Directions n) (v : Directions i)
    (e : ∀ l : ℕ, coord n l u = coord i l v) (j : ℕ) (z : ℕ → Ω) :
    h.jointRate (coord n) j z u = h.jointRate (coord i) j z v := by
  by_cases hj : j ≤ s.grid.k
  · have he : h.combined (coord n) j u = h.combined (coord i) j v := by
      funext l
      simp only [combined,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,e]
    rw [jointRate,jointRate,dif_pos hj,dif_pos hj]
    change (h.stripInput hj).grad.D (h.tape j z) (h.combined (coord n) j u) =
      (h.stripInput hj).grad.D (h.tape j z) (h.combined (coord i) j v)
    rw [he]
  rw [jointRate,jointRate,dif_neg hj,dif_neg hj]
  rfl

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {b : ℝ} {a : Plan b} {r : Method a.setup}
  {t : Gauge W φ r B A} {h} {l : ℕ}

/-- The vector field from the initial channels is unchanged on any
extension of the physical tape, including for all subsequent observations. -/
theorem RawMotion.extend (d : h.RawMotion j Γ I) (h' : t.Room w)
    (hl : j ≤ l) (ha : 1 ≤ A)
    (he : h.channels j = Pad.short (Nat.succ_le_succ hl) (h'.channels l))
    (hoff : d.off (j+1)) :
    ∃ d' : h'.RawMotion l Γ I, (∀ i, d'.off i ↔ d.off i) ∧
      ∀ i, d'.response i =ᵐ[ν₀]
        h'.jointResponse (coord (j+1)) d.perturb (d.offset : Measure Γ) i := by
  obtain ⟨x,hx⟩ := Pad.lift_coordinates W hl he d.measures d.pairs (d.offset : Measure Γ) ha hoff
  refine ⟨⟨d.offset,d.pairs,x⟩,fun _ => Iff.rfl,fun i => ?_⟩
  filter_upwards [hx] with z hz
  exact h'.coord_rate _ _ hz i z

end Room
end Gauge
end Critical.Shield.Method.Vary
