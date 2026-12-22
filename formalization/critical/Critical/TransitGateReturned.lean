import Critical.TransitShiftedChords
import Critical.TransitGatePairAdjustment
import Critical.TransitGateFullStart

/-! Apply the common two-scale adjustment on each returned endpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateReturnedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath




variable {rates : Contact.Rates} {u : ℝ}


variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting


variable {p f A z}

theorem Adjustments.chords (h : p.Adjustments f A z J u)
    (hσ : 8*(2*z.σ) < min (r.c/2) (d.s.β/120))
    (hc : p.CentralRead f A z J (8*(2*z.σ)) u)
    (hs : p.Suffix f A z J (8*(2*z.σ)) u rates)
    (hi : p.InteriorStart f A z rates u J) :
    p.ShiftedChords f A z rates u J := by
  refine ⟨hσ,?_⟩
  filter_upwards [h.shifted hc,hi,eventually_ge_atTop k] with j h₁ h₂ hk
  filter_upwards [h₁,h₂,hs] with i h hread hs
  intro hr x l hj hl hv hg hgo hp hclock
  refine h hr x l hj hl hv.1 hg hp hclock ?_
  rcases Nat.eq_or_lt_of_le hl with htop|hint
  · change l+1=i.last at htop
    rw [htop] at hgo hclock ⊢
    exact (hs x l (hk.trans hj) htop hgo hp hclock).1
  exact hread x l hj hint hv.1 hgo hp hclock

end Batch
end Critical.Shield.Method.Vary
