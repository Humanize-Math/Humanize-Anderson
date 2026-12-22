import Critical.TransitSameFast
import Critical.TransitLevelCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelSpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}

namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}


def LevelRate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ n, j ≤ n → n ≤ j+1 → ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
          |deriv (g.levelMeter w y c n) t| ≤ Real.exp (-(β*scale j)/30)/2

end Gauge


open Trajectory (Chart)
namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


variable {rates : Contact.Rates} {e : TailRange}


variable {p f A z} {κ : ℝ}

theorem FastControl.level (h : p.FastControl f A z J u κ)
    (h₀ : Gauge.LevelRate W φ m B b.B κ)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hσ : 8*(2*z.σ) < d.s.β/120) :
    p.LevelControl f A z J u := by
  refine h₀.mono fun T hT => hT.mono fun J' hJ' C hC => ?_
  have hD := hC.trans_le (le_max_left C z.D)
  obtain ⟨j₀,h₁⟩ := eventually_atTop.mp
    ((hJ' _ hD).and (p.level_cost f A z hs hj hJ data hσ (max C z.D) T))
  filter_upwards [h,eventually_ge_atTop j₀] with j h₂ hj₀
  filter_upwards [h₂] with i hi
  intro hready x l hl hl' hv _ hp _ w y hc hs hc' _ _ he g a c hpath hend
  obtain ⟨hd,hcost⟩ := h₁ l (hj₀.trans hl)
  have hfast := hi hready x l hl hl' hv hp
  have hw := ((p.installed f A z J).point (l+1) w).mass
  exact hcost hc hc' he hpath ⟨hw,hs⟩ hend (hd he hfast g hpath)

end Batch
end Critical.Shield.Method.Vary
