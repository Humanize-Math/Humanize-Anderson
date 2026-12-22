import PaperAlignment.CommonPrescribedCost

/-! Second moments of the moving charge on both the original and
resampled spaces. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ₀" => Method.supply P
local notation "Input" => ℝ × State × State
open Method ProbabilityTheory
namespace Position
variable {w u : Input} {X : ℝ} (p : a.Account X) (h : Position a w) (g : Position a u)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {R : ℝ}
theorem scale_window (h : Position a w) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ᶠ u in 𝓝 w, ∀ g : Position a u, RollingNoise.Box.Fits R g.indexScale := by
  let R := 3/2*Real.exp w.1
  have he := Real.exp_pos w.1
  have hr : R ≤ 1 := by
    have hh := Real.exp_le_exp.mpr (show w.1 ≤ -1 by linarith only [h.lo])
    rw [Real.exp_neg] at hh
    have hg : (Real.exp 1)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
    unfold R
    linarith only [hg,hh]
  refine ⟨R,by unfold R; positivity,hr,?_⟩
  have h₀ : Real.exp w.1 ∈ Ioo (R/2) R := by
    unfold R
    constructor <;> linarith only [he]
  filter_upwards [((Real.continuous_exp.comp continuous_fst).tendsto w).eventually
    (isOpen_Ioo.mem_nhds h₀)] with u hu
  intro g
  have he' : (g.indexScale:ℝ) = Real.exp u.1 := by
    change g.data.i.ε = _
    rw [data,record_scale,neg_neg]
  constructor
  · rw [he']; exact hu.1.le
  rw [he']; exact hu.2.le

include p

theorem charge_second (hr : 0 < R) (hr' : R ≤ 1)
    (hu : RollingNoise.Box.Fits R h.indexScale) (hv : RollingNoise.Box.Fits R g.indexScale) :
    Integrable (fun z => charge X h g z ^ 2) ν₀ ∧
      (∫ z, charge X h g z ^ 2 ∂ν₀) ≤ X^14 * dist w u ^ 2 := by
  have hX := p.pos
  have hh : R⁻¹ ≤ X := by
    have hr₀ := h.indexScale.property.1.trans hu.upper
    have hh := one_div_le_one_div_of_le (Real.exp_pos _) hr₀
    rw [one_div,one_div] at hh
    rw [← Real.exp_neg,neg_neg] at hh
    exact hh.trans p.exp_bound
  let F (z : ℕ → Ω) := ‖φ.sample (Seed.copy W 0) h.data.i.ε z -
    φ.sample (Seed.copy W 0) g.data.i.ε z‖
  have hx : Integrable (fun z => F z ^ 2) ν₀ ∧
      (∫ z, F z ^ 2 ∂ν₀) ≤ X^13 * dist w u ^ 2 := by
    obtain ⟨hi,hb⟩ := p.field (Real.exp_pos _) hr hr' hu hv
    refine ⟨hi,hb.trans (mul_le_mul ?_ (pow_le_pow_left₀ dist_nonneg (h.scale_dist g) 2)
      (sq_nonneg _) (by positivity))⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 12) hX.le).trans_eq
      (by ring)
  have he (z) : charge X h g z ^ 2 ≤ 2*X^10 * dist w u ^ 2 + 128 * F z ^ 2 := by
    change (X^5*dist w u+8*F z)^2 ≤ _
    nlinarith only [sq_nonneg (X^5 * dist w u - 8 * F z)]
  have hi := (integrable_const (μ := ν₀) (2*X^10 * dist w u ^ 2)).add (hx.1.const_mul 128)
  have hy : Integrable (fun z => charge X h g z ^ 2) ν₀ := by
    refine hi.mono' ?_ (.of_forall fun z => ?_)
    · have hF : Measurable F :=
        ((φ.measurable_sample (Seed.copy W 0) h.data.i.ε).sub
          (φ.measurable_sample (Seed.copy W 0) g.data.i.ε)).norm
      change AEStronglyMeasurable (fun z => (X^5 * dist w u + 8*F z)^2) ν₀
      exact ((measurable_const.add (measurable_const.mul hF)).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he z
  refine ⟨hy,(integral_mono hy hi he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (2*X^10 * dist w u ^ 2)) (hx.1.const_mul 128),
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul]
  have h₃ : 2*X^10 + 128*X^13 ≤ X^14 := by
    rw [pow_succ X 13]
    linarith only [mul_le_mul_of_nonneg_left p.large (by positivity : 0 ≤ X^13),
      pow_le_pow_right₀ p.one (by decide : 10 ≤ 13),show 0 ≤ X^13 by positivity]
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (dist w u)),hx.2]

theorem charge_full (hr : 0 < R) (hr' : R ≤ 1)
    (hu : RollingNoise.Box.Fits R h.indexScale) (hv : RollingNoise.Box.Fits R g.indexScale) :
    let F z := charge X h g (z : Space Ω).1
    MemLp F 2 μ₀ ∧ (∫ z, F z ^ 2 ∂μ₀) ≤ X^14 * dist w u ^ 2 := by
  intro F
  have hm : Measurable (charge X h g) :=
    measurable_const.add (measurable_const.mul
      (((φ.measurable_sample (Seed.copy W 0) h.data.i.ε).sub
        (φ.measurable_sample (Seed.copy W 0) g.data.i.ε)).norm))
  have hm' : Measurable F := hm.comp measurable_fst
  obtain ⟨hi,hb⟩ := charge_second p h g hr hr' hu hv
  have hp : MeasurePreserving Prod.fst μ₀ ν₀ := by
    refine ⟨measurable_fst,?_⟩
    change Measure.map Prod.fst ((ν₀).prod (gaussianReal 0 1)) = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨(memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).mpr
    ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi),?_⟩
  have he := integral_fun_fst (μ := ν₀) (ν := gaussianReal 0 1)
    (fun z => charge X h g z ^ 2)
  rw [measureReal_univ_eq_one,one_smul] at he
  exact he.le.trans hb

#print axioms charge_full
end Position
end Critical.Shield.Prescribed
