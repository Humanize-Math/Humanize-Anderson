import Critical.TransitArcFirstSecant
import Critical.TransitArcFirstMoments

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcLocalEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}

def FirstLocal (P : ProbabilityMeasure Ω) (T : Ω → Op) (C D κ J N : ℝ) (n : ℕ) : Prop :=
  ∃ w E : ℝ, ∃ j : ℕ, ∃ T₀ : Ω → Tape j,
    0 < w ∧ w ≤ 1 ∧ 0 ≤ E ∧ E ≤ J*N^n ∧ SeparateTape P T₀ (D*w) ∧
    Critical.Trajectory.FirstContact.Outer.Residual.Local P T₀ (localEntry T) w E D κ ∧
    ∀ {x y : UnitTorus} {f g : H₀}, Probe w x f → Probe w y g →
      RMS P (localEntry T f g) (w^2*(C/N))

theorem first_local_spread (P : ProbabilityMeasure Ω)
    (hd : 0 < D') (hk : 0 < κ) (hc : 1 ≤ C) (J : ℝ) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {T : Ω → Op} {Y : Ω → ℝ},
      FirstLocal P T C D' κ J N n → (∀ᵐ z ∂(P : Measure Ω), Y z = (localEntry T unitVector unitVector z).re) →
        firstSpread (P : Measure Ω) Y (N^(1/100:ℝ)) N := by
  filter_upwards [entry_price (P:=P) hd hk hc J n] with N h T Y ht hy
  obtain ⟨_,_,_,_,hw,hu,he,hj,hs,h₀,hm⟩ := ht
  exact h hw hu he hj hs h₀ hm hy

theorem first_local_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : 0 < D') (hk : 0 < κ) (hc : 1 ≤ C) (J : ℝ) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {M : ℝ} {g : Gauge W φ m B M}
      {a L : Coordinates.Kinetic} {b : ℝ → State} {σ r l Hs : ℝ} {Q : (ℕ → Ω) → Op},
      g.Line b r l → r ∈ Ioo (0:ℝ) 1 →
      (∀ᶠ u in 𝓝 r, Meter.Frame (g.gridPhase 0 (b u)) (kinetic (b u)) ∧
        Meter.Secure (g.gridPhase 0 (b u)) (g.grid.t 0) a Hs) →
      (∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase 0 (b u))
        (g.grid.t 0) a z) (Q z) r) →
      FirstLocal P₀ (g.firstOp a (b r)) C D' κ J N n →
      (∀ᶠ u in 𝓝[≠] r, FirstLocal P₀ (g.firstSecant a L b σ r u) C D' κ J N n) →
      firstSpread law₀ (g.firstSquare a (b r)) (N^(1/100:ℝ)) N ∧
      firstSpread law₀ (g.firstMark a L b σ r) (N^(1/100:ℝ)) N := by
  filter_upwards [first_local_spread P₀ hd hk hc J n] with N h M g a L b σ r l Hs Q hf hr he hz ht hq
  obtain ⟨θ,hθ⟩ := (𝓝[≠] r).exists_seq_tendsto
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hθ.eventually hq)
  refine ⟨h ht (.of_forall (g.first_entry a (b r))),
    g.first_secant_spread (hθ.comp (tendsto_add_atTop_nat k)) hf hr he hz ?_⟩
  intro i
  exact h (hk (i+k) (by omega)) (.of_forall fun _ => rfl)

end Gauge
end Critical.Shield.Method.Vary
