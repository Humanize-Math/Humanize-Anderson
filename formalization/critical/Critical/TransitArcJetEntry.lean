import Critical.TangentFlowWarmCounter
import Critical.TransitArcJetPanel
import Critical.TransitArcJetGeometry
import Critical.TransitArcJetLocal
import Critical.TransitArcJetFee
import Critical.AnnulusEvenCap

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcJetEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcJetEntryTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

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
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room

variable (h : s.Room w)
local notation "D₀" => UnitTorusDomain


open RealAxis.HeatSymbol


open Tangent.Even Tangent.Cubic.Warm
variable {γ : ℝ} (hw : ∀ᶠ u in 𝓝 w, s.Room u)

include hw in
theorem distant_entry (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (ht : SpatialTail q A γ) (hγ : 0 < γ) (hr : Board.ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hg : JetCut.Geometry A (Real.sqrt (radiusTime y)))
    (hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp (C*A)*σ)
    (hv : Capped ν₀ 4 (fun z => h.tangentJet j z v) (Real.exp (C*A)*σ))
    (p : Ends) (hd : A^2*Real.sqrt (radiusTime y) ≤ dist p.1 p.2) :
    ‖spatialMean ν₀ (h.heatedForm hj hy v) p‖ ≤ JetCut.tailPrice A γ C σ := by
  let r := Real.sqrt (radiusTime y)
  let R₀ := A^2/512*r
  have hp := hg.positive
  have hR : 0 < R₀ := hp.trans_le hg.radius
  have hd' : 257*R₀ < dist p.1 p.2 := by
    change 257*(A^2/512*r) < _
    change 0 < A^2/512*r at hR
    change A^2*r ≤ _ at hd
    linarith only [hd,hR]
  obtain ⟨B',d,hk'⟩ := hg.gate p.1
  obtain ⟨F,hF,hf⟩ := hv
  let T := ‖Trajectory.Body.kinetic v.2.1‖
  have hc : Bound ν₀ 4 (fun z => T+F z) (2*(Real.exp (C*A)*σ)) := by
    rw [two_mul]
    exact (Bound.constant (x:=T) ((Real.norm_of_nonneg (norm_nonneg _)).le.trans hk)).add hF
      (by decide)
  have he : 1 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,hr.1]
  have hu : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ Real.exp A^22 :=
    (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
        (pow_le_pow_right₀ he (by decide))
  have hv : time (-y) = radiusTime y := by rw [time,neg_neg];rfl
  have hs : Real.sqrt (s.grid.t j) ≤ R₀ := (Real.sqrt_le_sqrt
    ((s.grid.onArc hj hy).before.trans_eq hv)).trans hg.radius
  unfold spatialMean Cubic.avg JetCut.tailPrice
  refine Capped.mean (p:=4) (hc.capped.weighted (by positivity) ?_) (by decide)
  have hj' := (ae_restrict_iff' (h.safe_meas hj)).mp (h.tangentJet_eq hw hj v)
  filter_upwards [hf,hj'] with z hz hjet
  by_cases hu' : z ∈ h.safe j
  · have hs' := ht h hj hy hr hβ hp (Real.sq_sqrt (Alarm.Mass.pos _).le) hg.circle z
    refine (Shot.sample_distant (h.contact hj hy) (h.observation_time hj hy)
      (h.safe j) (fun z => h.tangentJet j z v) v.2.1 p z hu' hR hd' d
      (one_le_pow₀ he) hk' hu hs' ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · intro f g h₁ h₂
      dsimp only
      rw [hjet hu']
      exact h.jet_distant v z h₁ h₂ (by linarith only [hd',hR]) hj hs
    exact (add_le_add le_rfl hz).trans (le_abs_self (T+F z))
  simp only [heatedForm,Shot.probeRead,Set.indicator_of_not_mem hu',norm_zero]
  positivity

end Room
end Gauge
end Critical.Shield.Method.Vary
