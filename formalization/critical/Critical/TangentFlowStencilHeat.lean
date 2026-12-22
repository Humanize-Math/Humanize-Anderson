import Critical.TangentFlowStencilLimit
import Critical.TangentThirdDamping


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowStencilHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

/-! The contraction uses only a sixteenth of the heat for the input
norm. The remaining Gaussian pays for the trace in dimension four. -/

namespace Stencil

theorem heat_sum (a : RealAxis.HeatSymbol) (t : ℝ) (u : Finset I) :
    (∑ l ∈ u, multiplier a t l / damping (radiusTime t) l * weight (radiusTime t) l) ≤
      128 * Stay.traceMass := by
  have ht := pos t
  have hQ : matrixCube 1 (1/8) := by intro i j;norm_num
  have he (l : I) : multiplier a t l / damping (radiusTime t) l * weight (radiusTime t) l ≤
      8*(radiusTime t)^2 * Real.exp (-(radiusTime t/4)*matrixSymbol 1 l) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (damping_pos _ _)]
    simpa only [Complex.norm_real,Real.norm_of_nonneg (multiplier_pos a t l).le]
      using damping_bound a t l
  have hm := Stay.massive_trace hQ (show 0 < radiusTime t/4 by positivity) u
  refine (Finset.sum_le_sum (s:=u) (fun l _ => he l)).trans ?_
  rw [← Finset.mul_sum]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 128))

theorem contracted {Y : I → I → ℂ}
    (hD : 0 ≤ D)
    (h : ∀ l, Stencil (radiusTime t) (D*weight (radiusTime t) l)
      (fun k => damping (radiusTime t) l * (Y k l).re))
    (hs : ∀ k, Summable (fun l => (multiplier a t l:ℂ)*Y k l)) :
    Stencil (radiusTime t) (128*Stay.traceMass*D)
      (fun k => (∑' l, (multiplier a t l:ℂ)*Y k l).re) := by
  let s := radiusTime t
  have ht : 0 < s := pos _
  let M l := multiplier a t l / damping s l
  let V (l k : I) := ((multiplier a t l:ℂ)*Y k l).re
  have hv (l : I) : Stencil s (M l * (D*weight s l)) (V l) := by
    have hh := (h l).scale (div_pos (multiplier_pos a t l) (damping_pos s l)).le
    convert hh using 1
    ext k
    simp only [V,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [← mul_assoc,div_mul_cancel₀ _ (damping_pos _ _).ne']
  refine closed (p:=atTop) (Y:=fun u : Finset I => ∑ l ∈ u, V l) ?_ ?_
  · intro k
    simpa only [Function.comp_def,Finset.sum_apply,V,Complex.reCLM_apply,Complex.re_sum] using
      (Complex.reCLM.continuous.tendsto _).comp (hs k).hasSum
  intro u
  refine (finite (c:=fun l => M l * (D*weight s l)) ht.le (fun l _ => hv l)).weaken ht.le ?_
  simpa only [M,Finset.sum_mul,mul_comm D,mul_assoc] using
    (mul_le_mul_of_nonneg_right (heat_sum a t u) hD)

end Stencil

end Critical.Tangent.Cubic
