import Critical.AlarmTransportPath
import Critical.AlarmTransportResmooth

/-! Exact heat propagation of the differentiated and undifferentiated
relative kernels. The projected covariance has zero mass identically,
so differentiating that identity removes the mass of its source. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1250000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained)


local notation "μ" => (law P : Measure (Space Ω))


variable (h : v.p.Origin W φ L B) {j : ℕ} (hj : j ≤ r.k)
    {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))

include h hj ht in
theorem project_same (y : ℝ) :
    coeff (r.pairKernel y j t) 0 = 0 ∧
    ∀ {x : ℝ} (hx : x < y),
      spread hx (r.pairKernel x j t) = r.pairKernel y j t ∧
      spread hx (r.cubicKernel x j t) = r.cubicKernel y j t := by
  have hd := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  have hb := r.bound_field h.regular hj hc hd ht
  have hm := r.measurable_field h.regular hj ht unitVector
  exact ⟨two_zero μ hm hb (fun z => r.field_symm h hj ht z unitVector unitVector) y,
    fun {_} hx => ⟨two_spread μ hm hb hx _,three_spread μ hm hb hx _ _ _⟩⟩

include h hj in
theorem insertion_same (hu : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) (y : ℝ) :
    coeff (r.pairInsertion j t y) 0 = 0 ∧
    ∀ {x : ℝ} (hx : x < y),
      spread hx (r.pairInsertion j t x) = r.pairInsertion j t y ∧
      spread hx (r.cubicInsertion j t x) = r.cubicInsertion j t y := by
  obtain ⟨h₂,h₃⟩ := (r.projected_flow h hj y).2.2 t hu
  have he : ∀ᶠ u in 𝓝 t, u ∈ Icc (r.logRadius j) (r.logRadius (j+1)) :=
    Icc_mem_nhds hu.1 hu.2
  constructor
  · let T := (innerSL ℂ unitVector).restrictScalars ℝ
    refine (T.hasFDerivAt.comp_hasDerivAt t h₂).unique ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq ?_)
    exact he.mono (fun _ hz => (r.project_same h hj hz y).1)
  · intro x hx
    obtain ⟨h₂',h₃'⟩ := (r.projected_flow h hj x).2.2 t hu
    let T := (spread hx).restrictScalars ℝ
    exact ⟨(T.hasFDerivAt.comp_hasDerivAt t h₂').unique (h₂.congr_of_eventuallyEq
      (he.mono fun _ hz => ((r.project_same h hj hz y).2 hx).1)),
      (T.hasFDerivAt.comp_hasDerivAt t h₃').unique (h₃.congr_of_eventuallyEq
      (he.mono fun _ hz => ((r.project_same h hj hz y).2 hx).2))⟩

end Visit.Retained
end Critical.Shield.Alarm
