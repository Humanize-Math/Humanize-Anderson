import Critical.TransitArcRawPair
import Critical.MeterLoss

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRawChordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}

local notation "Input" => ℝ × State × State
variable {w v₀ : Input} {α : ℕ → ℝ} {a₁ a₂ : ℕ → Input} {S : Set (ℕ → Ω)}
open Tangent

theorem Room.raw_chord_limit (h : g.Room w) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hj : n ≤ g.grid.k) (hg : ∀ᵐ z ∂(law₀).restrict S, h.good n z)
    (h₁ : ∀ i, g.Room (a₁ i)) (h₂ : ∀ i, g.Room (a₂ i))
    (hf : Chord α a₁ a₂ w v₀) :
    ∀ᵐ z ∂(law₀).restrict S, Tendsto (fun i => (α i)⁻¹ •
      (g.potentialAt n (a₁ i) z - g.potentialAt n (a₂ i) z)) atTop
      (𝓝 (h.jet v₀ g.surface n z)) := by
  filter_upwards [hg,ae_restrict_of_ae (h.raw_chord g.surface_coupled h₁ h₂ hf),
    ae_restrict_of_ae (continuous_seq (Nat.zero_le _) hw hf.fst),
    ae_restrict_of_ae (continuous_seq (Nat.zero_le _) hw hf.snd)] with z hz hd he he'
  have hp := h.initial_chord h₁ h₂ hf hz.1 hd
  exact (velocity_chord h z h₁ h₂ hf ⟨hf.ne,he,he',hp⟩ hj hz.2).vel

theorem raw_curve_chord {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → U} {v : U} (hf : HasDerivAt f v r)
    (ht : Tendsto α atTop (𝓝[≠] 0)) :
    Chord α (fun i => f (r+α i)) (fun _ => f r) (f r) v := by
  have he : Tendsto (fun i => r+α i) atTop (𝓝[≠] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [add_zero] using (ht.mono_right nhdsWithin_le_nhds).const_add r
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    exact show r+α i ≠ r from fun h => hi (add_eq_left.mp h)
  refine ⟨ht.eventually self_mem_nhdsWithin,
    hf.continuousAt.tendsto.comp (he.mono_right nhdsWithin_le_nhds),tendsto_const_nhds,?_⟩
  simpa only [Function.comp_def,slope_def_module,add_sub_cancel_left] using
    (hasDerivAt_iff_tendsto_slope.mp hf).comp he

end Gauge
end Critical.Shield.Method.Vary
