import Critical.TangentSlotNearCouple

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearEarlyCapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearEarlyCapVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

variable {ρ : Measure (Z × Z)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {F : Z → ℂ} {U : Z → Op} {L : ℝ}

theorem early_single (hU : Capped (μ.restrict S) 128 U D)
    (hl : 0 ≤ L)
    (hu : ∀ᵐ z ∂μ.restrict S, ‖F z‖ ≤ L*(D+‖U z‖)) :
    Capped (μ.restrict S) 128 F (L*(2*D)) := by
  obtain ⟨Y,hY,hy⟩ := hU
  have hn := hY.pos
  have hc : Bound (μ.restrict S) 128 (fun _ => D) D :=
    (Bound.constant (μ:=μ) (Real.norm_of_nonneg hn).le).mono_measure Measure.restrict_le_self
  rw [two_mul]
  refine (hc.add hY (by decide)).capped.weighted hl ?_
  filter_upwards [hu,hy] with z hz ht
  exact hz.trans (mul_le_mul_of_nonneg_left ((add_le_add le_rfl ht).trans (le_abs_self _)) hl)

omit [IsProbabilityMeasure μ] in
theorem early_twins (h₁ : MeasurePreserving Prod.fst ρ μ)
    (h₂ : MeasurePreserving Prod.snd ρ μ) (hs : MeasurableSet S)
    (hU : Capped (μ.restrict S) 128 U D) (hl : 0 ≤ L)
    (hu : ∀ᵐ z ∂ρ.restrict (S ×ˢ S), ‖F z.1 - F z.2‖ ≤ L*(D+(‖U z.1‖+‖U z.2‖))) :
    Capped (ρ.restrict (S ×ˢ S)) 128 (fun z => F z.1 - F z.2) (2*(L*(2*D))) := by
  obtain ⟨Y₁,hY₁,hy₁⟩ := cap_marginal (Q:=S ×ˢ S) h₁ hs (fun _ hz => hz.1) hU
  obtain ⟨Y₂,hY₂,hy₂⟩ := cap_marginal (Q:=S ×ˢ S) h₂ hs (fun _ hz => hz.2) hU
  have hn := hU.pos
  have hc : Bound (ρ.restrict (S ×ˢ S)) 128 (fun _ => D) D :=
    (Bound.constant (μ:=ρ) (Real.norm_of_nonneg hn).le).mono_measure Measure.restrict_le_self
  have ht := hc.add (hY₁.add hY₂ (by decide)) (by decide)
  refine (ht.capped.weighted hl ?_).mono (by linarith only [mul_nonneg hl hn])
  filter_upwards [hu,hy₁,hy₂] with z hz ht₁ ht₂
  exact hz.trans (mul_le_mul_of_nonneg_left ((add_le_add le_rfl
    (add_le_add ht₁ ht₂)).trans (le_abs_self _)) hl)

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
