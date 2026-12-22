import Critical.TransitArcLoopGap
import Critical.TransitArcDuoPrice

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcLoopMeanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 512
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
local notation "χ" => compactTorusCharacter 1
variable {U : Tap → Slot Ω} {V : Channels Ω} {C s : ℝ}


variable {D g H : ℝ}

theorem paid_leg (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    ‖Cubic.coeff a t k‖ ≤ 2*radiusTime t * (leg (radiusTime t) k * leg (radiusTime t) k) := by
  rw [Cubic.coeff,Complex.norm_real,Real.norm_of_nonneg (multiplier_pos _ _ _).le,
    multiplier,leg,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg zero_le_two (pos t).le)
  have he : 1 + frequency k ≤ 2 * a.ω k := a.lower k
  have hh : frequency k/16 ≤ a.ω k := by linarith only [he,a.pos k]
  linarith only [mul_le_mul_of_nonneg_left hh (pos t).le]

theorem Costs.diagonal [IsFiniteMeasure μ] (h : Costs μ U (radiusTime t) D g H)
    (hu : Line μ U) (hv : bands U = slots (radiusTime t) V)
    (hd : 0 ≤ D) (hg : 0 ≤ g) (hh : 0 ≤ H) (a : RealAxis.HeatSymbol) (k : I) :
    ‖Feed.P μ a t V k‖ ≤ 2*(D*g) ∧ ‖Feed.tilt μ a t V k‖ ≤ 2*(D*H) := by
  have hs := pos t
  have h₀ : ‖avg μ (bands U k k).value‖ ≤ D*g/radiusTime t :=
    read_bound (by positivity) (((hu.top.represent le_top).pay k k).trans h.first)
  have h₁ : ‖avg μ (bands U k k).tangent‖ ≤ D*H/radiusTime t :=
    read_bound (by positivity) (((hu.one.represent le_rfl).pay k k).trans h.first')
  simp only [hv,slots,scale,mean,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (leg_pos _ _).le] at h₀ h₁
  have hb (x : ℂ) (A : ℝ) (hx : leg (radiusTime t) k * leg (radiusTime t) k * ‖x‖ ≤
      A/radiusTime t) : ‖Cubic.coeff a t k*x‖ ≤ 2*A := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (paid_leg a t k) (norm_nonneg _)).trans ?_
    linarith only [(le_div_iff₀ hs).mp hx]
  exact ⟨hb _ _ h₀,hb _ _ h₁⟩

theorem Costs.plain_zero [IsFiniteMeasure μ] (h : Costs μ U s D g H) (hu : Line μ U)
    (hv : bands U = slots s V) (hs : 0 < s) (hd : 0 ≤ D) (l : I) :
    damping s l * ‖Feed.C μ V l‖ ≤ D*g^2 := by
  have he : ‖pair μ (bands U 0 l).value (bands U l 0).value‖ ≤ D*g^2 :=
    read_bound (by positivity) ((hu.ordinary₂ hu (0,l) (l,0)).trans h.second)
  have hx : damping s l = Real.exp (-(s/16))*(leg s l*leg s l) := by
    rw [damping,matrixSymbol_one,leg,← Real.exp_add,← Real.exp_add]
    change Real.exp (-(s/16)*(1+frequency l)) = _
    congr 1
    ring
  simp only [hv,slots,scale,two,zero,Complex.ofReal_one,mul_one,one_mul,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (leg_pos _ _).le] at he
  have hp := leg_pos s l
  rw [hx,mul_assoc]
  exact (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith only [hs]))).trans he

end Warm
end Critical.Tangent.Cubic
