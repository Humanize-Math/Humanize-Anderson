import Critical.MeterDirections
import Critical.MeterFluctuation

/-! Quadratic bounds on the actual secant at a fixed observation
radius. The increment may have either sign and the starting point
may move with it. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

structure Shot (s : Gauge W φ m B A) (y : ℝ) : Prop where
  bound : s.grid.firstFace y ≤ s.grid.k
  arc : y ∈ s.grid.arc (s.grid.firstFace y)

namespace Shot
variable (p : s.Shot y)

def refValue (y : ℝ) := cutoffGreenSymbol (RealAxis.HeatSymbol.time (-y)) 1

theorem ref_pos (y : ℝ) : 0 < refValue y :=
  cutoffGreenSymbol_pos (RealAxis.HeatSymbol.time_pos _) zero_lt_one

open Classical in
def sample (w : Input) (z : ℕ → Ω) :=
  if h : s.Room w then
    ((⟪e₀,(h.contact p.bound p.arc).fixedG z e₀⟫_ℂ).re - refValue y)/refValue y^2
  else 0

theorem value (h : s.Room w) (z : ℕ → Ω) :
    p.sample w z =
      ((⟪e₀,(h.contact p.bound p.arc).fixedG z e₀⟫_ℂ).re - refValue y)/refValue y^2 := by
  rw [sample,dif_pos h]

private theorem entry (R : UnitTorusOperator) {K : ℝ} (hr : ‖R‖ ≤ K) :
    ‖(⟪e₀,R e₀⟫_ℂ).re‖ ≤ ‖e₀‖^2 * K := by
  rw [Real.norm_eq_abs]
  refine ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) (norm_nonneg _)))).trans_eq ?_
  ring

theorem scalar (h : s.Room w) :
    Integrable (fun z => (⟪e₀,(h.contact p.bound p.arc).fixedG z e₀⟫_ℂ).re) ν₀ := by
  let b := h.contact p.bound p.arc
  have hm := b.fixed_measurable h.near q.short
  refine (integrable_const (‖e₀‖^2*(b.S/(β/2)))).mono' ?_
    (.of_forall fun z => entry _ (b.fixed_spec h.near q.short z).2)
  exact (Complex.continuous_re.measurable.comp
    ((innerSL ℂ e₀).measurable.comp (hm.apply_continuousLinearMap e₀))).aestronglyMeasurable

theorem finite (w : Input) : Integrable (p.sample w) ν₀ := by
  by_cases h : s.Room w
  · have hh := ((p.scalar h).sub (integrable_const (refValue y))).div_const (refValue y^2)
    exact hh.congr (.of_forall fun z => (p.value h z).symm)
  exact (integrable_const (0:ℝ)).congr (.of_forall fun z => by rw [sample,dif_neg h])

theorem average (h : s.Room w) : s.view y w = ∫ z, p.sample w z ∂ν₀ := by
  simp_rw [p.value h]
  rw [integral_div,integral_sub (p.scalar h) (integrable_const _),
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  exact h.view_eq p.arc p.bound

theorem delta (h : s.Room w) (g : s.Room u) {z : ℕ → Ω} {r : ℝ}
    (hr : ‖(h.contact p.bound p.arc).fixedG z - (g.contact p.bound p.arc).fixedG z‖ ≤ r) :
    |p.sample w z - p.sample u z| ≤ (‖e₀‖^2/refValue y^2)*r := by
  rw [p.value h,p.value g,← sub_div,sub_sub_sub_cancel_right,abs_div,
    abs_of_pos (sq_pos_of_pos (ref_pos y)),div_mul_eq_mul_div,← Complex.sub_re,
    ← inner_sub_right,← ContinuousLinearMap.sub_apply,← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (entry _ hr) (sq_nonneg _)

theorem second :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {w u : Input}, s.Room w → s.Room u →
      Integrable (fun z => (p.sample w z - p.sample u z)^2) ν₀ ∧
        (∫ z, (p.sample w z - p.sample u z)^2 ∂ν₀) ≤ K * dist w u ^ 2 := by
  obtain ⟨K,hK,hs⟩ := s.response_square p.bound p.arc
  let L := ‖e₀‖^2/refValue y^2
  refine ⟨L^2*K,by positivity,?_⟩
  intro w u h g
  obtain ⟨D,hi,hd,hv⟩ := hs h g
  have hb (z : ℕ → Ω) : (p.sample w z - p.sample u z)^2 ≤ L^2*D z^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (p.delta h g (hv z)) _
  have hx : Integrable (fun z => (p.sample w z - p.sample u z)^2) ν₀ := by
    refine (hi.const_mul (L^2)).mono' ?_ (.of_forall fun z => ?_)
    · exact (((p.finite w).aemeasurable.sub (p.finite u).aemeasurable).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨hx,(integral_mono hx (hi.const_mul (L^2)) hb).trans ?_⟩
  rw [integral_const_mul,mul_assoc (L^2) K]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

theorem secants (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    ∃ K : ℝ, 0 ≤ K ∧ SquareSecants ν₀ p.sample w v K := by
  obtain ⟨K,hK,h⟩ := p.second
  refine ⟨K*‖v‖^2,by positivity,p.finite,?_⟩
  filter_upwards [offsets_base.eventually hw,(offsets_move v).eventually hw,
    self_mem_nhdsWithin] with a ha hb hh
  obtain ⟨hi,hd⟩ := h hb ha
  have ht : a.2 ≠ 0 := hh
  dsimp only [Tangent.change]
  simp only [div_pow]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans_eq ?_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
