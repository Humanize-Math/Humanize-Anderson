import Critical.TransitArcScalarTemplateSpeed
import Critical.TransitArcScalarTracked

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4



open Origin
local notation "H" => Origin.root N

open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}




variable {k : I} {n : ℕ}

theorem corner_combine (hn : Wide N) (hm : n+1 ≤ m) (r t : ℝ) :
    cornerCost N r t m + cornerCost N r t (n+1) ≤ cornerCost N r t n := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hk := zero_lt_one.trans_le hh
  have h₀ : 2*(H)^n ≤ (H)^(n+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith only [hn.2.1]) (by positivity)
  unfold cornerCost
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have he : 1/(H)^m ≤ 1/(H)^(n+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hh hm)
  refine (add_le_add he le_rfl).trans ?_
  rw [← two_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_one,one_mul] using h₀

def Defect (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω)
    (N σ r t : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  let b := base μ V
  let v := mark μ V σ
  let β := growth μ a t V
  let ν := response μ a t V σ
  let s := radiusTime t
  let z := mainSpeed μ a V t k
  ‖z.1 - (plainSlope s b β k : ℂ)‖ ≤
    cornerCost N r t 122*weight s k + ‖plainRemainder μ V t k‖/4 ∧
  (‖plainRemainder μ V t k‖ ≤ 4*cornerCost N r t 121*weight s k →
    ‖z.2 - (σ:ℂ)*markedSlope s b v β ν L k‖ ≤
      σ*(cornerCost N r t 112*weight s k) + ‖markedRemainder μ V σ t L k‖/4)

theorem control_defect (hn : Wide N) (hs : 0 < σ)
    (h : Loops μ a t Y)
    (hf : ∀ k, SplitSpeed μ a Y N σ r t k)
    (he : ∀ k, Defect μ a (Y t) N σ r t L k) :
    Controlled μ Y N σ r t L := by
  intro k
  obtain ⟨hl,hr,h₀,h₁⟩ := hf k
  obtain ⟨hd,hv⟩ := he k
  have hp := base_deriv h
  have hq := mark_deriv h σ
  have hw := (weight_pos (pos t) k).le
  let z := mainSpeed μ a (Y t) t k
  constructor
  · have hb := hl.hasDerivAt.sub (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (template_speed hp k))
    refine ⟨hb.differentiableAt,?_⟩
    rw [one_mul,show deriv (fun u => plainRemainder μ (Y u) u k) t = _ from hb.deriv]
    refine (norm_sub_le_norm_sub_add_norm_sub _ z.1 _).trans
      ((add_le_add h₀ hd).trans ?_)
    rw [← add_assoc,← add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (corner_combine hn (by decide : 121+1 ≤ 193) r t) hw) le_rfl
  intro he'
  have hb := hr.hasDerivAt.sub ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (templateMark_speed hp hq L k)).const_mul (σ:ℂ))
  refine ⟨hb.differentiableAt,?_⟩
  rw [show deriv (fun u => markedRemainder μ (Y u) σ u L k) t = _ from hb.deriv]
  refine (norm_sub_le_norm_sub_add_norm_sub _ z.2 _).trans
    ((add_le_add h₁ (hv he')).trans ?_)
  rw [← add_assoc,mul_assoc σ,← mul_add,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (corner_combine hn (by decide : 111+1 ≤ 133) r t) hw) hs.le) le_rfl

end Critical.Tangent.Cubic.Feed.Scalar
