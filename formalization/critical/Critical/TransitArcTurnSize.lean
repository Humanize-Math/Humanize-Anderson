import Critical.TransitArcTurnCell
import Critical.TangentFlowSpaceCharge

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcTurnSizeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance arcTurnSizeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

variable {v : ℂ} {ε : ℝ}


def Across₂ (s r A ε : ℝ) (F G : Tap → Tap → ℂ) : Prop :=
  ∀ p q, Joint s r (span₂ p q) (A/s^6) ε (F (sample p) (sample q)) (G (sample p) (sample q))

def Across₃ (s r A ε : ℝ) (F G : Tap → Tap → Tap → ℂ) : Prop :=
  ∀ p q z, Joint s r (span₃ p q z) (A/s^9) ε
    (F (sample p) (sample q) (sample z)) (G (sample p) (sample q) (sample z))

theorem Across₂.size_bound {F G : Tap → Tap → ℂ} (h : Across₂ s r A ε F G) (hc : CellBudget s r C) (he : 0 ≤ ε) :
    size₂ (G-F) ≤ ENNReal.ofReal (2*Real.exp 2*C^3*A*ε) := by
  have hs := hc.positive
  have ha := (h 0 0).1.nonneg
  let L := 2*Real.exp 2*(A/s^6)*ε
  have hl : 0 ≤ L := by unfold L; positivity
  refine le_trans (hc.sum_cell (A:=L*(C*s^2)^2) (by positivity) ?_)
    (le_of_eq (congrArg ENNReal.ofReal (by unfold L;field_simp;ring)))
  intro p
  refine hc.sum_fan (A:=L) (by positivity) (dist p.1 p.2) 1 p.1 ?_
  intro q
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((h p q).plain hc he
    (by unfold span₂ legs;positivity) (by decide : 3 ≤ 7))

theorem Across₃.size_bound {F G : Tap → Tap → Tap → ℂ} (h : Across₃ s r A ε F G) (hc : CellBudget s r C) (he : 0 ≤ ε) :
    size₃ (G-F) ≤ ENNReal.ofReal (2*Real.exp 2*C^5*A*ε*s) := by
  have hs := hc.positive
  have ha := (h 0 0 0).1.nonneg
  let L := 2*Real.exp 2*(A/s^9)*ε
  have hl : 0 ≤ L := by unfold L; positivity
  refine le_trans (hc.sum_cell (A:=L*(C*s^2)^2*(C*s^2)^2) (by positivity) ?_)
    (le_of_eq (congrArg ENNReal.ofReal (by unfold L;field_simp;ring)))
  intro p
  refine hc.sum_fan (A:=L*(C*s^2)^2) (by positivity) (dist p.1 p.2) 1 p.1 ?_
  intro q
  refine hc.sum_fan (A:=L) (by positivity) (span₂ p q) 3 p.1 ?_
  intro z
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((h p q z).plain hc he
    (by unfold span₃ span₂ legs;positivity) (by decide : 5 ≤ 7))

local notation "π₄" => Measure.prod (ν) (ν)

def bill (s : ℝ) (F : Tap → Tap → ℂ) :=
  ∫ z : Ends × Ends, charWeight s (z.1.1-z.2.2)*‖F (sample z.1) (sample z.2)‖ ∂(π₄)

theorem Across₂.weighted {F G : Tap → Tap → ℂ}
    (h : Across₂ s r A ε F G) (hc : CellBudget s r C) (he : 0 ≤ ε) :
    bill s (G-F) ≤ s*(32*overhead C r*A*ε) := by
  have hs := hc.positive
  have ht := (h 0 0).1.nonneg
  have ha : 0 ≤ A := by simpa [hs.ne'] using mul_nonneg ht (pow_nonneg hs.le 6)
  unfold bill
  refine (hc.sum_double (A:=2*Real.exp 2*(A/s^6)*ε*(16384*s*r^4)) (by positivity)
    (fun p => mul_nonneg (hs.le.trans (char_weight hs _).1) (norm_nonneg _)) ?_).trans ?_
  · intro p
    refine (h p.1 p.2).weighted hc he _ ?_ (by decide : 3 ≤ 6)
    rw [dist_zero_right,← dist_eq_norm,span₂,legs]
    exact (le_add_of_nonneg_left dist_nonneg).trans (le_add_of_nonneg_left dist_nonneg)
  have he' : C^3 ≤ C^7 := pow_le_pow_right₀ hc.cost (by decide)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he'
        (by positivity : 0 ≤ 1024*r^4*Real.exp 2)) (by norm_num : (0:ℝ) ≤ 32)) ha) he) hs.le)
  field_simp
  ring

end Warm
end Critical.Tangent.Cubic
