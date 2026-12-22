import Critical.AnnulusRawGrid
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitScaledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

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
local instance orbitScaledSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitScaledBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local


namespace RawMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (d : h.RawMotion j Γ I)
  (c : ℝ) (hc : |c| ≤ 1)

def scaled : h.RawMotion j Γ I where
  offset := d.offset
  pairs := { d.pairs with
    weight := fun i k => c*d.pairs.weight i k
    coeff := by
      intro p hp
      rw [mul_div_assoc,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (d.pairs.coeff p hp) }
  measures := d.measures

theorem scaled_term (t : Γ) (p : I × I) (z : ℕ → Ω) :
    (d.scaled c hc).perturb.term t p z = c • d.perturb.term t p z := by
  change (-(c*d.pairs.weight p.1 p.2)/d.pairs.denom p.1) •
    (d.perturb.localY t p.1 z • d.perturb.h t p.2 -
      d.perturb.noise t p.2 z • d.perturb.primitive t p.1 z) = _
  rw [← mul_neg,mul_div_assoc,mul_smul]
  rfl

theorem scaled_raw (t : Γ) (z : ℕ → Ω) :
    (d.scaled c hc).perturb.raw t z = c • d.perturb.raw t z := by
  rw [Motion.raw,Motion.raw,Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => d.scaled_term c hc t p z

theorem scaled_response (i : ℕ) (z : ℕ → Ω) :
    (d.scaled c hc).response i z = (c:ℂ) • d.response i z := by
  have he : (d.scaled c hc).perturb.average (d.offset : Measure Γ) z =
      c • d.perturb.average (d.offset : Measure Γ) z := by
    simp only [Motion.average,d.scaled_raw c hc,integral_smul]
  change h.jointRate (coord (j+1)) i z ((d.scaled c hc).perturb.average
    (d.offset : Measure Γ) z) = _
  rw [he,map_smul,Complex.coe_smul]
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem scaled_off {i : ℕ} : (d.scaled c hc).off i ↔ d.off i := Iff.rfl

end RawMotion
end Room
end Gauge
end Critical.Shield.Method.Vary

