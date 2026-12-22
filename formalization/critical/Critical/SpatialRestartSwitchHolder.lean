import Critical.SpatialRestartSwitchNear
import Critical.TransitArcOriginPoint



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderHolderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance switchHeaderHolderProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Even
variable {X Y : Ω → ℂ} {E : Set Ω} {p q : ℕ} [IsProbabilityMeasure μ]

theorem discounted_event (ht : 0 ≤ t) (hm : MeasurableSet E)
    (he : μ.real E ≤ Real.exp (-(8*t)))
    (h : Bound μ p X B) (hq : q ≤ p) (hd : 3/16 ≤ 1/(q:ℝ)-1/(p:ℝ)) :
    Bound μ q (E.indicator X) (B * Real.exp (-(3*t/2))) := by
  have hh := h.mono_measure (Measure.restrict_le_self (s:=E))
  have hb := h.pos
  refine Bound.indicator ⟨by positivity,hh.measured,?_⟩ hm
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Nat.cast_le.mpr hq) hh.measured).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.ofReal_mul hb]
  apply mul_le_mul' hh.upper
  have h₀ : μ E ≤ ENNReal.ofReal (Real.exp (-(8*t))) := by
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ E)] using
      ENNReal.ofReal_le_ofReal he
  have hd' : 0 ≤ 1/(q:ℝ)-1/(p:ℝ) := le_trans (by norm_num) hd
  refine (ENNReal.rpow_le_rpow h₀ hd').trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hd', ←Real.exp_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hd ht]

theorem dropped_switch (ht : 0 ≤ t) (hm : MeasurableSet E)
    (he : μ.real E ≤ Real.exp (-(8*t))) (hq : q ≤ p) (hq' : q ≠ 0)
    (hd : 3/16 ≤ 1/(q:ℝ)-1/(p:ℝ))
    (hx : Bound μ p X B) (hy : Bound μ p Y B)
    (h : Bound μ p (Eᶜ.indicator (X-Y)) (B * Real.exp (-(3*t/2)))) :
    TurnMoments μ X Y p q (3*B) (Real.exp (-(3*t/2))) := by
  have hb := hy.pos
  have hd' := hx.sub hy (show p ≠ 0 by omega)
  refine ⟨hx.measured,hy.measured,(hy.mono (by linarith : B ≤ 3*B)).upper,
    (hd'.mono (by linarith : B+B ≤ 3*B)).upper,?_⟩
  change Bound μ p (X-Y) (B+B) at hd'
  have hh := (discounted_event ht hm he hd' hq hd).add (h.limit hq) hq'
  have hi : (fun z => E.indicator (X-Y) z + Eᶜ.indicator (X-Y) z) = X-Y := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  rw [hi] at hh
  exact hh.upper.trans_eq (congrArg ENNReal.ofReal (by ring))

namespace LongEntry

theorem upper {X : (ℕ → Ω) → ℂ} {p : Ends} (h : LongEntry W X n p s r B) :
    Bound ν₀ n X B := by
  obtain ⟨hb,Y,hy,hc⟩ := h
  have hh : Bound ν₀ n Y 1 :=
    ⟨zero_le_one,hc.meas.aestronglyMeasurable,by rw [ENNReal.ofReal_one]; exact hc.bound⟩
  have hm : AEStronglyMeasurable X ν₀ :=
    (aestronglyMeasurable_const.mul hc.meas.aestronglyMeasurable).congr hy.symm
  refine (hh.weighted hb hm ?_).mono (by rw [mul_one])
  filter_upwards [hy] with z hz
  rw [hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb]

end LongEntry

end Warm
end Critical.Tangent.Cubic

