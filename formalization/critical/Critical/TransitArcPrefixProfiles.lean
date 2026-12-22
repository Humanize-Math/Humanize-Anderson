import Critical.TransitArcShiftedLaw
import Critical.TransitArcProfileFees
import Critical.TransitArcPrefixModes

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcProfileBandsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

structure PrefixProfiles (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y N δ ξ : ℝ) (d : GridDrop.Rates β C₀ Z₀ θ₁) where
  E : ℕ → ℝ
  bands : let b := v.prefixTable y p z c k i r
          Meter.AngularBounds law₀ (b.d b.n) (b.t b.n) (anchor p z k i) (b.P b.n)
            N (N^ξ) (N^(2*ξ)*(Meter.arcWeight N j p z k/N))
  terminal : N*Meter.primary law₀ (v.prefixSeries y p z c k i r) (τ (-y)) (anchor p z k i) ≤ 256/β →
             Meter.EndMoments law₀ (v.prefixSeries y p z c k i) (τ (-y))
               (trajectory p z k i) r (anchor p z k i) (normalizedDirection N j p z k)
               (Meter.arcWeight N j p z k) (profileError δ N) N
  profiles : let b := v.prefixTable y p z c k i r
              ∀ n < b.n, Meter.Trace.Remainder law₀ (b.d n) (b.t n) (b.t (n+1))
                (b.time n) (b.time (n+1)) (anchor p z k i) (normalizedDirection N j p z k)
                (b.P n) (Meter.arcWeight N j p z k / N) (E n)
  tiles : v.PrefixShifts p z c k i r y (normalizedDirection N j p z k)
    (Meter.arcWeight N j p z k / N) d
  paid : ∑ l ∈ Finset.range (v.grid.firstFace y+1), E l ≤ N^(-δ)/N

theorem PrefixProfiles.modes (h : v.PrefixProfiles p z c k i r y N δ ξ d)
    (h₀ : ProfileConstants β D₀ K C) (h₁ : ProfileWindow δ K C N)
    (h₂ : ShiftPrice β C₀ Z₀ θ₁ (scale j))
    (hw : 0 < Meter.arcWeight N j p z k) :
    Nonempty (v.PrefixModes p z c k i r y K N δ D₀ ξ d) := by
  have hn := zero_lt_one.trans_le h₁.large
  have hD := h₀.control.positive
  refine ⟨⟨D₀,C,profileError δ N,h.E,h₀.control,h₀.space,h₀.cap,h₁.first,
    ⟨h₀.size,_,_,?_,?_,h.bands⟩,h.terminal,h.profiles,Or.inr (h.tiles.shifted h₂),
    by linarith only [h₀.range,hD],le_rfl,h.paid.trans ?_,h₁.last⟩⟩
  · exact mul_le_mul_of_nonneg_right h₀.cost (by positivity)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀.cost (by positivity))
      (div_pos hw hn).le
  have hh := le_mul_of_one_le_left (by positivity : 0 ≤ N^(-δ)/N)
    (show 1 ≤ (K/2)/4 by linarith only [h₀.ample.long])
  exact hh.trans_eq (by ring)

end Gauge
end Critical.Shield.Method.Vary
