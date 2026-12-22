import Critical.TangentFlowSpaceHeat


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceColumnsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
variable {s : ℝ} {k : I} {V : Channels Ω}

omit [MeasurableSpace Ω] in
theorem Columns.washed {z : Ω} {X Y : H} (h : Columns V (radiusTime t) k z X Y)
    (u : Finset I) :
    ‖∑ l ∈ u, Cubic.coeff a t l * productRow V k l z‖ ≤
      5184*radiusTime t*spread (radiusTime t) k k * (‖wash t X‖*‖wash t Y‖) := by
  have h₀ := washed_pair (a:=a) (t:=t) k X Y
    (fun l => (V k l).value z) (fun l => (V l k).tangent z) h.left h.pull u
  have h₁ := washed_pair (a:=a) (t:=t) k Y X
    (fun l => (V k l).tangent z) (fun l => (V l k).value z) h.push h.right u
  simp only [productRow,mul_add,Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₀).trans_eq (by ring))

theorem washed_mean {X Y : Ω → H}
    (hb : Balanced μ V) (ha : ∀ i j, Admissible μ (V i j))
    (hs : Summable (fun l => Cubic.coeff a t l * meanSource μ V k l))
    (hv : ∀ᵐ z ∂μ, Columns V (radiusTime t) k z (X z) (Y z))
    (hi : Integrable (fun z => ‖wash t (X z)‖*‖wash t (Y z)‖) μ) :
    ‖∑' l, Cubic.coeff a t l * meanSource μ V k l‖ ≤
      5184*radiusTime t*spread (radiusTime t) k k * ∫ z, ‖wash t (X z)‖*‖wash t (Y z)‖ ∂μ := by
  refine le_of_tendsto' hs.hasSum.norm fun u => ?_
  have h₀ := product_mean hb ha k
  have he (l) : Cubic.coeff a t l * meanSource μ V k l =
      ∫ z, Cubic.coeff a t l * productRow V k l z ∂μ := by
    rw [(h₀ l).2,avg,integral_const_mul]
  simp_rw [he]
  rw [← integral_finset_sum u (f:=fun l z => Cubic.coeff a t l * productRow V k l z)
    (fun l _ => (h₀ l).1.const_mul _),← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul _) (hv.mono fun _ hz => hz.washed u)


open TwoLoop.Return.Difference.Fourth (even even_apply)
variable {U : Tap → Slot Ω} {C : ℝ}
def WashedPrice (μ : Measure Ω) (V : Channels Ω) (t C : ℝ) :=
  ∀ k, ∃ X Y : Ω → H, (∀ᵐ z ∂μ, Columns V (radiusTime t) k z (X z) (Y z)) ∧
    Integrable (fun z => ‖wash t (X z)‖*‖wash t (Y z)‖) μ ∧ radiusTime t^2*(∫ z, ‖wash t (X z)‖*‖wash t (Y z)‖ ∂μ) ≤ C

theorem WashedPrice.raw (h : WashedPrice μ V t C)
    (hb : Balanced μ V) (ha : ∀ i j, Admissible μ (V i j))
    (hs : ∀ k, Summable (fun l => Cubic.coeff a t l * meanSource μ V k l))
    (k : I) : |force μ a t V k| ≤
      5184*C/radiusTime t*(1+radiusTime t*frequency k)^2 := by
  have ht := pos t
  have hf (l : I) :
      |(∑' r, Cubic.coeff a t r * meanSource μ V l r).re| ≤
        5184*C/radiusTime t*(1+radiusTime t*frequency l)^2 := by
    obtain ⟨X,Y,hv,hi,hc⟩ := h l
    refine (Complex.abs_re_le_norm _).trans ((washed_mean hb ha (hs l) hv hi).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 5184))
        ht.le) (sq_nonneg _))
    unfold spread;field_simp;ring
  have he := hf (-k)
  rw [opposite_frequency] at he
  rw [force,even_apply,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((abs_add_le _ _).trans
    ((add_le_add (hf k) he).trans_eq (by ring)))

theorem washed_force [IsFiniteMeasure μ] (h : Line μ U)
    (hv : bands U = slots (radiusTime t) V)
    (hc : charge₂ μ U (radiusTime t) ≤ radiusTime t*(C/4000257))
    (hd : Stencil (radiusTime t) (2048*(C/4000257))
      (smooth (radiusTime t) (fun k => (disconnected μ a t V k).re)))
    (hr : WashedPrice μ V t (C/4000257))
    (hb : Balanced μ V) (ha : ∀ i j, Admissible μ (V i j))
    (hs : ∀ k, Summable (fun l => Cubic.coeff a t l * meanSource μ V k l))
    (hw : ∀ k, radiusTime t ≤ weight (radiusTime t) k)
    (hu : radiusTime t ≤ 1) :
    Variation (force μ a t V) (radiusTime t) (radiusTime t) (pairCost (2048*C)) := by
  have he := duo_force h hv hc hd hs hw
  have ht := pos t
  have hp := Stay.traceMass_nonneg
  have hn : 0 ≤ C := by linarith only [hd.positive]
  have hc' : 5184*(C/4000257) ≤ pairCost (2048*(C/4000257)) := by
    unfold pairCost
    linarith only [hn,mul_nonneg hp hn]
  rw [show pairCost (2048*C) = 4000257 * pairCost (2048*(C/4000257)) by unfold pairCost;ring]
  exact restore he ht hu fun k => (hr.raw hb ha hs k).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc' ht.le) (sq_nonneg _))
end Warm

end Critical.Tangent.Cubic
