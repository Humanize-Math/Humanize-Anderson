import Critical.OrdinaryLayerPayment
import Critical.OrdinaryMemoryTrack

/-! The projected pair source keeps the dependence on the preceding mean.
Its initial layer is integrated separately. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}

open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}

namespace Ordinary
open Mean.PairPath OffBall.Source.Boot WickPrefix


open MeanPath

theorem pair_layer (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ H D T : ℝ, 0 ≤ H ∧ 0 ≤ D ∧ 0 ≤ T ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ b.j, ∀ t ≤ r.logRadius (r.k+1),
        ∀ U : ℝ, 0 ≤ U →
        (∀ l ≤ j, ∀ s ∈ b.p.r.arc l, s ≤ t → value b.p P l s ≤ U) →
        (full b).Layer coarseCovarianceOrder j t
          (H*tiny N^1024 + T/N*U) (D*tiny N^1018) := by
  obtain ⟨A,D,hA,hD,h₃⟩ := third_bound (scope:=scope) h hb d
  obtain ⟨M,hM,h₂⟩ := pair_size (scope:=scope) h hb d
  obtain ⟨R,_,hR,_,h₁⟩ := cumulants (scope:=scope) h hb d
  obtain ⟨F,hF,hf⟩ := restore_first
  obtain ⟨C,hC,hc⟩ := pair_source
  have he := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  refine ⟨C*(A+2*(F*R)*M),C*D,2*C*M,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,he.eventually (eventually_ge_atTop (2*Real.pi))]
    with N h₁ h₂ h₃ hπ
  intro b ha hv r j hj t ht U hU hmean i hi x hx hxe
  subst N
  have ho := hv.1.origin
  have h₀ := hi.trans hj
  have hl := scan_arc (b:=b) h₀ hx
  obtain ⟨hr,hy⟩ := Vary.Gauge.inside_arc r (h₀.trans_lt b.inside) hl (hxe.trans ht)
  have he : courseField b.p i x = (full b).field i x := track_field (full b) ho h₀ hx
  have hm := h₂ b rfl hv r i hr x hy
  rw [← retained_field ho r hr hy,he] at hm
  obtain ⟨_,hG,_,hG'⟩ := ho.reference i
  obtain ⟨he',hπ'⟩ := (full b).small_radii ho hπ h₀ hx
  have hu := (full b).mean_regular ho d.moving h₀ hx
  have hv' := hmean i hi x hl hxe
  have hbase := (h₁ b rfl hv i h₀ x hl).1.2
  rw [MeanPath.value,he] at hv'
  rw [level,he] at hbase
  have hfirst : fullCost μ₀ ((full b).field i x) x physicalMeanEndpointOrder ≤
      U + (F*R)/b.p.i.length := by
    refine (hf hu.input hu.field).trans (add_le_add hv' ?_)
    exact (mul_le_mul_of_nonneg_left hbase hF).trans_eq (by ring)
  refine (hc hG hG' he' hπ' hu.input hu.real hu.field).trans ?_
  exact pair_payment b.p.i.length_pos hC hU (mul_nonneg hF hR) (raw_nonneg (n:=2) _ _)
    hfirst hm (h₃ b rfl hv r i h₀ x hx (hxe.trans ht))

end Ordinary
end Critical.Shield.Method
