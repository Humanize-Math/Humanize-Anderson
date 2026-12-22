import Critical.AlarmAlignTransfer

/-! No extra regularity, positivity or low-order moment premise is
needed for constant-mean continuation on a physical gauge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignUniformInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}



variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      ∀ s : Gauge W φ m B N, s.Works J R ∧ 1/Real.sqrt N ≤ β/256 := by
  obtain ⟨l,hl⟩ := (all_sound W φ m d hh hb hδ hu hT).exists
  filter_upwards [hl,eventually_gt_atTop (0:ℝ)] with R hR hr
  have hs : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  filter_upwards [hR] with J hJ
  filter_upwards [hJ,clock_bound W φ q m,scalm W φ q m d.moving (rateAt l) hr,
    hs.eventually (ge_mem_nhds (show 0 < β/256 from div_pos q.beta (by norm_num)))]
    with N hn hc hsc hsize
  intro s
  refine ⟨⟨hr,fun x hx => ⟨_,(hn N le_rfl s hx).inward⟩,
    fun x hx => hc s hx,?_⟩,hsize⟩
  intro x hx ht
  exact hsc s hx (s.final_face x) ((hn N le_rfl s hx).orders ht (s.final_face x))

end Gauge
end Critical.Shield.Method.Vary
