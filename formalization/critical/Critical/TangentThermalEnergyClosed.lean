import Critical.TangentFlowPulseMove
import Critical.SpatialTotalPhysical
import Critical.OriginFieldRamp
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalEnergyClosureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



variable {Y : ℝ} (a : s.Account Y) {z : ℕ → Ω} {b : ℕ → Input}
  (g : ∀ i, s.Room (b i))


open Spatial
open scoped ENNReal
local notation "ν" => (volume : Measure UnitTorus)

private theorem fourth_closed {C : ℝ} (hc : 0 ≤ C) :
    IsClosed {u : UnitTorusL2 | Spatial.Fourth.Cost u C} := by
  convert Graph.sublevel (ENNReal.ofReal C) using 1
  ext u
  change _ ∧ _ ↔ Graph.extended u ≤ _
  constructor
  · intro ⟨hi,hb⟩
    rw [Graph.extended,← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal hb
  intro hh
  refine ⟨⟨((Lp.stronglyMeasurable u).norm.pow 4).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => by positivity)).mpr
      (hh.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [Graph.fourth_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hc)

private theorem uniform_closed_heat (D : ℝ) :
    IsClosed {f : UnitTorusL2 | ∀ᵐ u ∂ν, ‖f u‖ ≤ D} := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hh : ∀ᵐ v ∂ν, ∀ i, ‖u (n i) v‖ ≤ D := ae_all_iff.mpr fun i => hu (n i)
  filter_upwards [hh,hn] with v hv hlim
  exact le_of_tendsto hlim.norm (.of_forall hv)

theorem thermal_closed {S D : ℝ} (hD : 0 ≤ D) :
    IsClosed {f : UnitTorusL2 | Spatial.Fourth.Charge f y S A D S} := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  refine ⟨(fourth_closed (mul_nonneg hD (sq_nonneg _))).mem_of_tendsto hf
    (.of_forall fun i => (hu i).power),?_⟩
  intro σ n hσ hn h₁ h₂ h₃ h₄
  have hh := ((Sync.heat hσ hn).continuous.tendsto f).comp hf
  exact (uniform_closed_heat D).mem_of_tendsto hh
    (.of_forall fun i => (hu i).smooth hσ hn h₁ h₂ h₃ h₄)


private theorem moving_charge {c : Contact (ℕ → Ω) β}
    {d : ℕ → Contact (ℕ → Ω) β} {M : ℕ → ℝ} {D C τ : ℝ} (hD : 0 ≤ D)
    (hz : ¬ HeatCharge c z τ A D C) (ha : ∀ i, A ≤ M i)
    (hs : ∀ i, (d i).S = c.S)
    (hg : Tendsto (fun i => (d i).G z) atTop (𝓝 (c.G z))) :
    ∀ᶠ i in atTop, ¬ HeatCharge (d i) z τ (M i) D C := by
  unfold HeatCharge at hz
  simp only [not_forall] at hz
  obtain ⟨f,hf,hp,hn⟩ := hz
  have hf' : Continuous (fun T : Op => T f) := by fun_prop
  have ht := (hf'.tendsto _).comp hg
  have hk := thermal_closed (A:=A) (y:=τ) (S:=c.S) hD
  filter_upwards [ht.eventually (hk.isOpen_compl.mem_nhds hn)] with i hi
  intro h'
  have hb : Spatial.Fourth.Charge ((d i).G z f) τ c.S (M i) D c.S := by
    rw [← hs i]
    exact h' f hf (by rwa [hs i])
  exact hi ⟨hb.power,fun hσ hn h₁ h₂ => hb.smooth hσ hn h₁ (h₂.trans (ha i))⟩

include a in
theorem heat_charge_open (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    {C D : ℝ} (hD : 0 ≤ D)
    (hz : ¬ HeatCharge (h.contact hj hy) z s.startTime A D C)
    (ha : ∀ i, A ≤ -(b i).1)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ¬ HeatCharge ((g i).contact hj hy) z s.startTime (-(b i).1) D C := by
  exact moving_charge (c:=h.contact hj hy) (d:=fun i => (g i).contact hj hy)
    (M:=fun i => -(b i).1) hD hz ha
    (fun i => ((g i).true_arc_time hj hy).trans (h.true_arc_time hj hy).symm)
    (h.moving_arc_green a g hj hy he)

end Room
end Gauge
end Critical.Shield.Method.Vary
