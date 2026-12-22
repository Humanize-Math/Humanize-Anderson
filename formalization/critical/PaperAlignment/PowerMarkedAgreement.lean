import PaperAlignment.PowerMarkedSeed
import PaperAlignment.PowerMarkedWindow
import PaperAlignment.PowerMarkedFaceFinal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedAgreementFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


open Spatial.Fourth RealAxis.HeatSymbol

open private bounded_pair from PaperAlignment.PowerGradientRiesz

variable {γ κ Z : ℝ} {a : Contact (ℕ → Ω) β} {z z' : ℕ → Ω}

def SeedSample (h : s.Room w) {t : ℝ} (y : MarkSite s t) (z : ℕ → Ω)
    (κ Z C γ : ℝ) : Prop :=
  let a := h.contact y.bound y.arc
  let r := Real.exp t
  r ≤ 1 ∧ (∀ x, ScaledEighth (markedColumn a z x) x κ r Z) ∧
  (∀ p : Atom, ∀ u : FullNoise,
    markedJump a z (h.jointRate noiseSlot 0 z u) p = h.seedJump a z u p) ∧
  ∀ (p : Atom) (M : ℝ), 0 ≤ M → dist p.1 p.2 ≤ M*r/8 →
    ∀ z', h.sharedTape y.k z z' p.1 (M*r) →
      Real.exp (γ*M)^4*‖markedColumn a z p.1-markedColumn a z' p.1‖ ≤ C ∧
      Real.exp (γ*M)^4*‖markedColumn a z p.2-markedColumn a z' p.2‖ ≤ C

variable {h}

theorem SeedSample.compare {y : MarkSite s t} (hk : 0 < κ) (hg : 0 < γ)
    {Y : ℝ} (hY : 0 ≤ Y) (hp : 8*twinUnit hk C (Z^4) ≤ Y)
    (hz : h.SeedSample y z κ Z C γ) (hz' : h.SeedSample y z' κ Z C γ)
    (p : Atom) (M : ℝ) (hm : 0 ≤ M) (hx : dist p.1 p.2 ≤ M*Real.exp t/8)
    (hh : h.sharedTape y.k z z' p.1 (M*Real.exp t)) (e : ℂ →L[ℝ] ℝ) (he : ‖e‖ ≤ 1) :
    let a := h.contact y.bound y.arc
    ‖h.markedGradient 0 z a p e - h.markedGradient 0 z' a p e‖ ≤
      |w.2.1.2.1| * Y * Real.exp (-(γ*M)) := by
  intro a
  obtain ⟨hu,hz,h₁,hf⟩ := hz
  obtain ⟨_,hz',h₂,_⟩ := hz'
  obtain ⟨hd,hd'⟩ := hf p M hm hx z' hh
  have hc : 1 ≤ Real.exp (γ*M) := Real.one_le_exp_iff.mpr (mul_nonneg hg.le hm)
  let u := h.markedGradient 0 z a p e - h.markedGradient 0 z' a p e
  apply bounded_pair (by positivity)
  rw [inner_sub_left,marked_pair,marked_pair,h₁ p,h₂ p,← map_sub]
  refine ((e.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)).trans ?_
  have hb := h.seed_twin hk (Real.exp_pos _) hu (h.true_arc_time y.bound y.arc) hc
    hz hz' p hd hd' u
  rw [Real.exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀' (Real.exp_pos _)]
  exact hb.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring))

end Room
end Gauge
end Critical.Shield.Method.Vary

