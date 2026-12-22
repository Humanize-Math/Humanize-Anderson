import Critical.TangentSlotNearCouple

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance relayClosureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance relayClosureVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}




variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {μ : Measure Z} {ν : Measure Y} {p : ℕ} {D : ℝ} {S : Set Z} {Q : Set Y}
    {f : Y → Z} {E : Type} [NormedAddCommGroup E] {V : Z → E}


theorem relay_side [IsFiniteMeasure ν] {τ : ℝ} (hf : MeasurePreserving f ν μ)
    (hs : MeasurableSet S) (ht : Q ⊆ f ⁻¹' S)
    (hq : ν.real Q ≤ τ)
    (hV : ∀ ρ : Measure Z, ρ ≤ μ.restrict S → ρ.real Set.univ ≤ τ → Capped ρ 128 V D) :
    Capped (ν.restrict Q) 128 (fun y => V (f y)) D := by
  let ρ := (ν.restrict Q).map f
  have hh : MeasurePreserving f (ν.restrict Q) ρ := ⟨hf.measurable,rfl⟩
  have hp : ρ ≤ μ.restrict S := by
    refine Measure.le_iff.mpr fun U hU => ?_
    have he := (restrict_law hf hs).measure_preimage (s:=U) hU.nullMeasurableSet
    rw [←he, ←hh.measure_preimage (s:=U) hU.nullMeasurableSet]
    exact (Measure.restrict_mono ht le_rfl) _
  have ht' : ρ.real Set.univ ≤ τ := by
    rw [Measure.real,←hh.measure_preimage (s:=Set.univ) MeasurableSet.univ.nullMeasurableSet,
      Set.preimage_univ,Measure.restrict_apply_univ]
    exact hq
  obtain ⟨U,hU,hu⟩ := hV ρ hp ht'
  exact ⟨_,hU.lift _ hh,hh.quasiMeasurePreserving.ae hu⟩

theorem relay_cover {S Q : Set Z} (hs : MeasurableSet S) (hq : MeasurableSet Q)
    {A B : ℝ} (h : Capped (μ.restrict Q) 128 V A)
    (g : Capped (μ.restrict (S \ Q)) 128 V B) :
    Capped (μ.restrict S) 128 V (A+B) := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨W,hW,hw⟩ := g
  have hd := hs.diff hq
  refine ⟨_,((hU.indicator hq).add (hW.indicator hd) (by decide)).mono_measure
    Measure.restrict_le_self,?_⟩
  refine (ae_restrict_iff' hs).mpr ?_
  filter_upwards [(ae_restrict_iff' hq).mp hu,(ae_restrict_iff' hd).mp hw] with z hz ht hz'
  by_cases hv : z ∈ Q
  · rw [Set.indicator_of_mem hv,Set.indicator_of_not_mem
      (show z ∉ S \ Q from fun h => h.2 hv),add_zero]
    exact hz hv
  rw [Set.indicator_of_not_mem hv,Set.indicator_of_mem (show z ∈ S \ Q from ⟨hz',hv⟩),zero_add]
  exact ht ⟨hz',hv⟩

theorem relay_failure {ρ : Measure (Z × Z)} [IsProbabilityMeasure ρ]
    (h₁ : MeasurePreserving Prod.fst ρ μ)
    (h₂ : MeasurePreserving Prod.snd ρ μ) (hs : MeasurableSet S)
    {Q : Set Z} (hq : MeasurableSet Q) {A B τ : ℝ} {F : Z → ℂ}
    (hτ : 2*μ.real (S \ Q) ≤ τ)
    (hh : Capped (ρ.restrict (Q ×ˢ Q)) 128 (fun z => F z.1 - F z.2) A)
    (hF : ∀ ν : Measure Z, ν ≤ μ.restrict S → ν.real Set.univ ≤ τ → Capped ν 128 F B) :
    Capped (ρ.restrict (S ×ˢ S)) 128 (fun z => F z.1 - F z.2) (A+2*B) := by
  let U := (S ×ˢ S) \ (Q ×ˢ Q)
  have he : U ⊆ Prod.fst ⁻¹' (S \ Q) ∪ Prod.snd ⁻¹' (S \ Q) := by
    rintro z ⟨h,h'⟩
    by_cases hz : z.1 ∈ Q
    · exact .inr ⟨h.2,fun hx => h' ⟨hz,hx⟩⟩
    exact .inl ⟨h.1,hz⟩
  have ht : ρ.real U ≤ τ := by
    refine ((measureReal_mono he).trans (measureReal_union_le _ _)).trans ?_
    simp only [Measure.real,h₁.measure_preimage (hs.diff hq).nullMeasurableSet,
      h₂.measure_preimage (hs.diff hq).nullMeasurableSet,←two_mul]
    exact hτ
  rw [two_mul]
  refine relay_cover (hs.prod hs) (hq.prod hq) hh ?_
  exact (relay_side h₁ hs (fun _ hz => hz.1.1) ht hF).sub
    (relay_side h₂ hs (fun _ hz => hz.1.2) ht hF) (by decide)

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
