import Critical.SpatialRestartPairPhase
import Critical.SpatialRestartPairHeat
import Critical.SpatialRestartPairKernel
import Critical.SpatialRestartPairMoment



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderPairUndoFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance switchHeaderPairUndoProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "π₄" => Measure.prod (ν) (ν)
variable {U : Tap → Slot Ω} {V : Channels Ω} {σ N : ℝ} {k i j l a' : I}

theorem pair_restore_move (p q : Ends) (hs : 0 < s) (hk : s*frequency k ≤ 1) (h : i+l=j+a')
    (hi : frequency i ≤ frequency k) (hj : frequency j ≤ frequency k)
    (hl : frequency l ≤ frequency k) (ha : frequency a' ≤ frequency k) :
    ‖(restorePair s i j l a' : ℂ) * (phase i j p * phase l a' q) - 1‖ ≤
      Real.sqrt (s*frequency k) + 4*Real.sqrt (frequency k)*span₂ p q := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (phase i j p * phase l a' q) _).trans
    (add_le_add ?_ (pair_phase p q h hi hj hl ha))
  rw [← sub_one_mul,norm_mul,norm_mul,phase_norm,phase_norm,mul_one,mul_one]
  exact restore_gap hs hk hi hj hl ha

theorem Two.undo {F : Tap → Tap → ℂ} (ht : Two s r A F) (hc : CellBudget s r C)
    (hf : SpatialPair F) (hk : s*frequency k ≤ 1) (h : i+l=j+a')
    (hi : frequency i ≤ frequency k) (hj : frequency j ≤ frequency k)
    (hl : frequency l ≤ frequency k) (ha : frequency a' ≤ frequency k) :
    ‖(restorePair s i j l a' : ℂ)*F (tap i j) (tap l a') - F (tap 0 0) (tap 0 0)‖ ≤
      13*Real.sqrt (s*frequency k)*(overhead C r*A) := by
  have hs := hc.positive
  have he := (ht 0 0).nonneg
  have hA : 0 ≤ A := by simpa [hs.ne'] using mul_nonneg he (pow_nonneg hs.le 6)
  have hz (x : Ends) : phase 0 0 x = 1 := by simp [phase,torusOperatorModeFn]
  rw [hf.2 i j l a',hf.2 0 0 0 0,← integral_const_mul,← integral_sub
    ((SpatialPair.weighted hf.1 i j l a').const_mul _) (SpatialPair.weighted hf.1 0 0 0 0)]
  refine (norm_integral_le_integral_norm _).trans ((hc.sum_double
    (A:=13*Real.sqrt (s*frequency k)/s * (Real.exp 2*(A/s^6)*(1024*s*r^4)))
    (by positivity) (fun _ => norm_nonneg _) ?_).trans ?_)
  · intro p
    dsimp only
    rw [hz,hz,one_mul,one_mul,← mul_assoc (phase i j _),← mul_assoc,← sub_one_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_right (pair_restore_move _ _ hs hk h hi hj hl ha)
      (norm_nonneg _)).trans ((ht p.1 p.2).movement hc _)
  have he' : C^3 ≤ C^7 := pow_le_pow_right₀ hc.cost (by decide)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he'
      (by positivity : 0 ≤ 1024*r^4*Real.exp 2)) hA) (by positivity))
  field_simp
  ring

end Warm
end Critical.Tangent.Cubic

