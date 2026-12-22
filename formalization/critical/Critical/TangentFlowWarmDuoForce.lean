import Critical.TangentFlowWarmDuoMeasure


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmDuoForceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open TwoLoop.Return.Difference.Fourth (even even_apply)
variable {U : Tap → Slot Ω} {V : Channels Ω} {C s : ℝ}

/-- The two-point term is peeled from the diagonal before summation. The
same heat kernel is retained on the two external legs throughout. -/
theorem duo_force [IsFiniteMeasure μ] (h : Line μ U)
    (hv : bands U = slots (radiusTime t) V)
    (hc : charge₂ μ U (radiusTime t) ≤ radiusTime t*C)
    (hd : Stencil (radiusTime t) (2048*C)
      (smooth (radiusTime t) (fun k => (disconnected μ a t V k).re)))
    (hs : ∀ k, Summable (fun l => Cubic.coeff a t l * meanSource μ V k l))
    (hw : ∀ k, radiusTime t ≤ weight (radiusTime t) k) :
    Variation (smooth (radiusTime t) (force μ a t V))
      (radiusTime t) (radiusTime t) (pairCost (2048*C)) := by
  let s := radiusTime t
  let p k := Real.exp (-(s/16)*frequency k)
  let Y k l := (p k : ℂ)*d2 μ (V k l) (V l k)
  have he (k : I) :
      HasSum (fun l => Cubic.coeff a t l * Y k l) ((p k:ℂ)*
        ((∑' l, Cubic.coeff a t l * meanSource μ V k l) - disconnected μ a t V k)) := by
    refine (((hs k).hasSum.sub (hasSum_ite_eq k (disconnected μ a t V k))).mul_left _).congr_fun ?_
    intro l
    by_cases hl : l = k
    · subst l
      simp only [meanSource,disconnected,if_true,mul_add,add_sub_cancel_right,Y]
      ring
    simp [meanSource,Y,hl]
    ring
  let Z k := (∑' l, Cubic.coeff a t l * Y k l).re
  have hh : Stencil (radiusTime t) (128*Stay.traceMass*(2048*C)) Z := by
    refine Stencil.contracted (a:=a) (Y:=Y) hd.positive ?_ (fun k => (he k).summable)
    intro l
    have hu := discounted h hv (pos t) hc l
    have hm : 2048*(radiusTime t*C) ≤ 2048*C*weight (radiusTime t) l :=
      (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hw l) hd.positive)
    refine Eq.mp (congrArg (Stencil _ _) (funext ?_)) (hu.weaken (pos _).le hm)
    intro k
    simp only [Y,p,s,smooth,Complex.re_ofReal_mul]
    ring
  have hf : smooth (radiusTime t) (force μ a t V) = even
      (Z + smooth (radiusTime t) (fun k => (disconnected μ a t V k).re)) := by
    funext k
    have hy (i : I) : Z i =
        p i*((∑' l, Cubic.coeff a t l * meanSource μ V i l).re-(disconnected μ a t V i).re) := by
      unfold Z
      rw [(he i).tsum_eq,Complex.re_ofReal_mul,Complex.sub_re]
    simp only [force,smooth,even_apply,Pi.add_apply,hy,p,s,opposite_frequency]
    ring
  rw [hf]
  exact (hh.add hd (pos t).le).variation

end Warm

end Critical.Tangent.Cubic
