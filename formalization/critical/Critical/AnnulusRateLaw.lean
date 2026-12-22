import Critical.AnnulusRateMeasure

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance annulusRateLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

open Topology

private theorem restricted_input_cont {E : Set UnitTorus} (hE : MeasurableSet E) :
    Continuous (restrictedTorusL2 E hE) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun u v => ?_)
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  have hu : ⇑(restrictedTorusL2 E hE u) =ᵐ[ν] E.indicator u := MemLp.coeFn_toLp _
  have hv : ⇑(restrictedTorusL2 E hE v) =ᵐ[ν] E.indicator v := MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (restrictedTorusL2 E hE u) (restrictedTorusL2 E hE v),
    Lp.coeFn_sub u v,hu,hv] with z h h' hu' hv'
  rw [h,h',Pi.sub_apply,Pi.sub_apply,hu',hv']
  by_cases hz : z ∈ E <;> simp [hz]


theorem GoodRMS.change_law {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {μ : Measure Z} {ν₂ : Measure Y} [IsFiniteMeasure μ]
    {β M t : ℝ} {u : Z → UnitTorusL2} {v : Y → UnitTorusL2}
    (h : GoodRMS μ u t β M) (hu : Measurable u) (hv : Measurable v)
    (he : ν₂.map v = μ.map u) :
    GoodRMS ν₂ v t β M := by
  let price := (25*Real.sqrt t)^4*Real.exp (β*M/200)
  let A := {f : UnitTorusL2 | ∀ x : UnitTorus,
    ‖restrictedTorusL2 (Metric.ball x (Real.sqrt t)) measurableSet_ball f‖^2 ≤ price}
  have ha : IsClosed A := by
    unfold A
    rw [Set.setOf_forall]
    exact isClosed_iInter fun _ =>
      isClosed_le ((restricted_input_cont measurableSet_ball).norm.pow 2) continuous_const
  obtain ⟨E,_,hp,hh⟩ := h
  have hc := ha.measurableSet.compl
  refine ⟨v ⁻¹' Aᶜ,hc.preimage hv,?_,?_⟩
  · rw [Measure.real,← Measure.map_apply hv hc,he,Measure.map_apply hu hc]
    refine le_trans (measureReal_mono ?_) hp
    intro z hz
    by_contra hn
    refine hz (show u z ∈ A from ?_)
    intro x
    rw [restrictedTorusL2_norm_sq]
    exact hh z hn x
  · intro y hy x
    have hh : v y ∈ A := not_not.mp hy
    rw [← restrictedTorusL2_norm_sq measurableSet_ball]
    exact hh x

end Critical.Shield.Reset

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance annulusRateLawInst₂ : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact Topology
variable {A t : ℝ} {D : Set ℝ} {s : Gauge W φ m B N}
  {y : Contact (Space Ω) β}

namespace SequenceAt

variable (d : SequenceAt W φ m B J A N M s x i t)


include d in
theorem rms (hi : Face (s.rolling M x) t i) (hy : Solution (s.rolling M x) i t y)
    {v : ℝ} (hv : 0 < v) (hτ : (s.rolling M x).τ ≤ 9*v) (h₁ : 24*Real.sqrt v ≤ 1/2) :
    GoodRMS (supply P) y.response v β M := by
  obtain ⟨U,he,hu⟩ := continuous_response s continuousOn_id d.cont d.lower d.upper d.safe
    d.countable hi.bound hi.inside
  have hh : U M = y.response := he M d.last y (by rw [d.atEnd]; exact hy)
  rw [← hh]
  refine GoodRMS.limit (v := U ∘ d.r) (d.tend.mono_right nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [hu] with z hz
    exact (hz _ d.last).tendsto.comp d.tend
  intro n
  let l := d.r n
  have hi' := d.inside n
  obtain ⟨w,hw⟩ := rolling_solution s (d.safe _ hi') (d.lower _ hi') (d.upper _ hi')
    hi.bound hi.inside
  change GoodRMS (supply P) (U l) v β l
  rw [he l hi' w hw]
  exact enlarge_estimate (d.estimates n w hw).1 hv hτ h₁

end SequenceAt
end Critical.Shield.Reset
