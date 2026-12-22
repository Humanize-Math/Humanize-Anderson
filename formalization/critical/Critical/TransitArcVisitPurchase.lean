import Critical.TransitArcVisitRates
import Critical.TransitArcVisitReserve
import Critical.TransitArcVisitLocalRate
import Critical.TransitArcVisitStable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitPurchaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 690000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}


variable {a₀ : State} {c : ℝ}



variable [StandardBorelSpace Ω] [Nonempty Ω]

def VisitEstimate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B γ κ N : ℝ) : Prop :=
  ∀ {A : ℝ} {g : Gauge W φ m B A} {w : Input} {e : State} {L : ℝ}
    (p : g.Shot (-γ*N)) (h : g.Room w), (∀ᶠ u in 𝓝 w, g.Room u) →
    A ≤ -w.1 → N/3 ≤ A → A ≤ 4*N → N/3 ≤ L →
    g.Account (Real.exp (2*A)) → radiusTime (-γ*N) ≤ d.s.β/2/2 →
    ‖direction e‖ ≤ Real.exp (8*A) → ‖kinetic e‖ ≤ A^2 →
    (ν₀).real (h.safe (g.grid.firstFace (-γ*N)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) →
    p.FixedLocal h (direction e) (Shot.Rate (direction e) A (Real.exp (-A/9)) (-γ*N)) →
    ∃ a : ℝ, p.HarmonicSigned h (direction e) a ∧
      a + 9*Real.exp (-(L/2)) ≤ signedPrice κ N

theorem visit_estimate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B : ℝ)
    (hu : γ ≤ 1/1000) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) :
    ∀ᶠ N in atTop, VisitEstimate W φ m B γ κ N := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Shot.iso_moment W φ m B)
  obtain ⟨C,hC,hC'⟩ := Shot.visit_input_uniform Ω _ s.beta
  have hγ : 0 < γ := by linarith only [hk,hk']
  filter_upwards [eventually_ge_atTop (12:ℝ),visit_reserve C hu hk hk',
    eventually_ge_atTop (3*Shot.transportStart (d.s.β/2)),
    eventually_ge_atTop (3*T),eventually_ge_atTop (3/γ)]
    with N hn he h₁ h₂ h₃ A g w e L p h hw ha hl hr hL b ht hv hkin hs hlocal
  obtain ⟨U,htr,hlo⟩ := hlocal
  have h₀ : 0 ≤ N := by linarith only [hn]
  have hn' : 1 ≤ A := by linarith only [hl,hn]
  have hy : -γ*N ≤ -3 := by linarith only [(div_le_iff₀ hγ).mp h₃]
  have hy' : -A/100 ≤ -γ*N := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu h₀,h₀]
  have hp := hT _ (show T ≤ A by linarith only [h₂,hl]) p h ha hy' hy
  have h₄ : -A ≤ -γ*N := by linarith only [hn',hy']
  have hv' : ‖direction e‖ ≤ Real.exp (10*A) :=
    hv.trans (Real.exp_le_exp.mpr (by linarith only [hn']))
  refine ⟨_,p.harmonic_local h b h₄ (by linarith only [ht,s.beta]) hw hv' hs
    (htr.harmonic (by linarith only [hl,h₁]) h₄) hC (hC' p h hy) hlo (one_le_pow₀ hn') hp,?_⟩
  exact he hl hr hL (v:=direction e) hkin


end Batch
end Critical.Shield.Method.Vary
