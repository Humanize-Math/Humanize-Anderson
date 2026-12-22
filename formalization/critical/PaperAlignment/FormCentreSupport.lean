import PaperAlignment.FormCentreClosed
import PaperAlignment.FormCentreCoordinates

/-! Lift the actual nonzero correction to Euclidean observation coordinates. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance centreProofFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)}

namespace Centres

open Classical OffBall.Source.Rows

open Removal
variable {x : ℕ → ℝ} {ρ : ℕ → ℕ} {u : ℕ → ℕ → Ω} {D : ℝ} {η : ℕ → ℝ}


def supports (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (f : ℕ → Frame Ω m) (x : ℕ → ℝ) (ρ : ℕ → ℕ) (u : ℕ → ℕ → Ω) (n d : ℕ) :=
  closure (active W (f (ρ n)) (x (ρ n)) (u n) d)

def Localized (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (f : ℕ → Frame Ω m) (x : ℕ → ℝ) (ρ : ℕ → ℕ) (u : ℕ → ℕ → Ω)
    (η : ℕ → ℝ) (N : ℕ) : Prop :=
  Fixed (supports W f x ρ u) η N ∧
  ∃ c : ℕ → Fin N → Coordinates 4, ∀ d : ℕ,
    ∀ y ∈ limitPoints (fun n => supports W f x ρ u n d),
      ∃ i, dist y (c d i) ≤ η d

theorem locate
    (hs : ∀ d : ℕ, ∀ M : ℝ, 1 ≤ M → ∀ᶠ n in atTop,
      ∀ z ∈ E n, Covered W (f n) (x n) z D d M)
    (ht : Tendsto (fun n => Real.exp (x (ρ n))) atTop (𝓝 0))
    (hr : ∀ d, Tendsto (fun n => scale (f (ρ n)) (x (ρ n)) d) atTop (𝓝 (η d)))
    (hρ : StrictMono ρ) (hu : ∀ n, u n ∈ E (ρ n)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ Localized W f x (ρ ∘ τ) (u ∘ τ) η ⌈D⌉₊ := by
  let A (n d : ℕ) := active W (f (ρ n)) (x (ρ n)) (u n) d
  let w (n d : ℕ) := scale (f (ρ n)) (x (ρ n)) d
  have hh : Packed A w ⌈D⌉₊ := by
    intro d M hM
    have he := ht.mul (tendsto_const_nhds (x := M) |>.add (hr d))
    rw [zero_mul] at he
    filter_upwards [hρ.tendsto_atTop.eventually (hs d M hM),
      he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hm
    exact covered (hn _ (hu n)) hm
  obtain ⟨τ,hτ,hh⟩ := hh.fixed hr
  exact ⟨τ,hτ,hh.closed,hh.closed.limits⟩

end Centres
end Critical.Shield.Alarm.Selection
