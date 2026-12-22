import Critical.TangentSlotNearLaw

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearCoupleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearCoupleVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


theorem cap_four [IsProbabilityMeasure μ] (hs : MeasurableSet S)
    (h : Capped (μ.restrict S) 128 V D) : Capped (μ.restrict S) 4 V D := by
  obtain ⟨U,hU,hu⟩ := h
  have hh := ((hU.indicator hs).limit (by decide : 4 ≤ 128)).mono_measure
    (Measure.restrict_le_self (s:=S))
  refine ⟨_,hh,?_⟩
  filter_upwards [hu,ae_restrict_mem hs] with z hz ht
  rw [Set.indicator_of_mem ht]
  exact hz

variable {ρ : Measure (Z × Z)} {A B : ℝ} {F G : Z → ℂ}

theorem cap_on_twins (h₁ : MeasurePreserving Prod.fst ρ μ)
    (h₂ : MeasurePreserving Prod.snd ρ μ) (hs : MeasurableSet S)
    (h : Capped (μ.restrict S) 128 F A) :
    Capped (ρ.restrict (S ×ˢ S)) 128 (fun z => F z.1 - F z.2) (2*A) := by
  rw [two_mul]
  exact (cap_marginal (Q:=S ×ˢ S) h₁ hs (fun _ hz => hz.1) h).sub
    (cap_marginal h₂ hs (fun _ hz => hz.2) h) (by decide)

theorem joined_single [IsProbabilityMeasure μ] (hs : MeasurableSet S)
    (hh : Capped (μ.restrict S) 128 (fun z => F z - G z) A)
    (hl : Capped (μ.restrict S) 128 G B) :
    Capped (μ.restrict S) 4 F (A+B) := by
  refine cap_four hs ((hh.add hl (by decide)).major ?_)
  exact .of_forall fun z => by rw [sub_add_cancel]

theorem joined_twins [IsProbabilityMeasure ρ]
    (h₁ : MeasurePreserving Prod.fst ρ μ)
    (h₂ : MeasurePreserving Prod.snd ρ μ) (hs : MeasurableSet S)
    (hh : Capped (μ.restrict S) 128 (fun z => F z - G z) A)
    (hl : Capped (ρ.restrict (S ×ˢ S)) 128 (fun z => G z.1 - G z.2) (2*B)) :
    Capped (ρ.restrict (S ×ˢ S)) 4 (fun z => F z.1 - F z.2) (2*(A+B)) := by
  rw [mul_add]
  refine cap_four (hs.prod hs) (((cap_on_twins h₁ h₂ hs hh).add hl (by decide)).major ?_)
  exact .of_forall fun z => le_of_eq (congrArg norm (by abel))

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
