import Critical.AlarmForceRates
import Critical.AlarmForcePath

/-! The leading Gaussian approximation of second-order slots and the connected hierarchy imply the variance conclusion. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance forceBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


namespace Mass.Force

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x b N κ τ : ℝ}

def Hierarchy (μ : Measure Z) (V : Z → UnitTorusOperator) (x b N κ τ : ℝ) : Prop :=
  let u := small N
  Arity μ V x b (u^7) (u^7) (u^11+u^7*Real.exp (-τ)) (u^15) (u^19) κ

theorem Hierarchy.control (d : Hierarchy μ V x b N κ τ) (hn : 1 ≤ N) (hk : 0 < κ)
    (h : Inputs V D a x) (h₀ : ∀ p, (∫ z, evaluation μ V x z p ∂μ) = 0) :
    let H := 10*small N
    (|radiusTime x * ∫ z, Kernel.constant V z ∂μ| ≤ H/Real.sqrt N ∧
      |b| ≤ H/Real.sqrt N/fourthRoot N) ∧
    Pointwise μ V x b (H/N/fourthRoot N) (H/N/N + H/N*Real.exp (-τ)) κ := by
  obtain ⟨hl,hu,ha,hb⟩ := small_budget hn (Real.exp_pos (-τ)).le
  unfold Hierarchy at d
  dsimp only at d
  refine ⟨⟨?_,?_⟩,(d.reduce (small_sizes (small_pos _).le (small_le hn) (Real.exp_pos _).le)
    hk).bound h h₀ ha hb⟩
  · have he (z) : col V x 0 z = evaluation μ V x z 0 + (∫ z, Kernel.constant V z ∂μ : ℝ) := by
      change col V x 0 z = ⟪H x 0,centeredColumn μ V z⟫_ℂ + _
      rw [centeredColumn,inner_sub_right,inner_smul_right,h_unit,mul_one,sub_add_cancel]
      rfl
    obtain ⟨_,hc⟩ := h.point μ 0
    have hc' := d.meanCol 0
    simp_rw [he] at hc'
    rw [integral_add hc.integrable (integrable_const _),h₀,zero_add,integral_const,
      measureReal_univ_eq_one,one_smul,Complex.norm_real,Real.norm_eq_abs] at hc'
    rw [abs_mul,abs_of_pos (Mass.pos _),mul_comm]
    exact ((le_div_iff₀ (Mass.pos x)).mp hc').trans hl
  · have hc := (d.colMark 0).leading
    rw [Complex.norm_real,Real.norm_eq_abs,mul_one] at hc
    exact hc.trans hu

end Mass.Force

namespace Visit.Retained

variable (r : v.Retained)

local notation "N" => v.p.i.length

def KernelHierarchy (κ : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.Hierarchy (law P : Measure (Space Ω)) (r.field j x) x (r.profile j x)
      N κ (x - r.logRadius 0)

theorem KernelHierarchy.points {r : v.Retained} {κ : ℝ}
    (d : r.KernelHierarchy κ) (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hn : 1 ≤ N) (hk : 0 < κ) : r.PointControl (10*Force.small N) κ := by
  have he (j) (hj : j ≤ r.k) (x) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :=
    (d j hj x hx).control hn hk (r.inputs h hj hx) (r.smooth_center h hmv hj hx).1
  exact ⟨mul_nonneg (by norm_num) (Force.small_pos _).le,
    fun j hj x hx => (he j hj x hx).1,
    fun j hj x hx => (he j hj x (Ioo_subset_Icc_self hx)).2⟩

end Visit.Retained

structure AritySources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ A κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).KernelHierarchy κ

theorem AritySources.anchors {step : ∀ n, (b n).Retained}
    (d : AritySources W φ L B step) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : Anchors W φ L B step := by
  obtain ⟨A,κ,hκ,hs⟩ := d.smooth
  have ht := (Force.small_tendsto.comp hl).const_mul 10
  rw [mul_zero] at ht
  refine PointSources.anchors ?_ hmv hl r
  refine ⟨A,κ,_,hκ,ht,?_⟩
  filter_upwards [hs,hl.eventually (eventually_ge_atTop (1:ℝ))] with n hn h₁
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.points hc.origin hmv h₁ hκ⟩

end Critical.Shield.Alarm
