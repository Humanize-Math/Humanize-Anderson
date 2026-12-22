import Critical.FastControl
import Critical.FastCurveMark
import Critical.FastOrbit

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastcontrolFastCurveMarkSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open scoped NNReal
open Coordinates
set_option maxHeartbeats 630000

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ≥0}
  {b : ℝ → Modes.Sample Ω} {r N W K δ D ξ J C : ℝ} {w : Fast}

def pulse (b : ℝ → Modes.Sample Ω) (t : ℝ) (a : Kinetic) : ℝ → Ω → Op :=
  Tight.jet (fun u => reaction (b u) t a)

namespace Regular
variable (h : Regular b t a M J C)
include h

theorem tight (hr : r ∈ Ioo (0:ℝ) 1) (z : Ω) :
    ∃ K : Set E₀, IsCompact K ∧ ∀ᶠ u in 𝓝[≠] r, ∀ v : E₀, ‖v‖ = 1 →
      slope (fun s => reaction (b s) t a z) r u v ∈ K := by
  have hr' := Ioo_subset_Icc_self hr
  obtain ⟨K,hK,hs⟩ := ((h.safe _ hr').origin.compact z).image_closedBall_subset_compact
    (radius M J C)
  refine ⟨K,hK,?_⟩
  have he : ∀ᶠ u in 𝓝[≠] r, u ∈ Icc (0:ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  filter_upwards [he,self_mem_nhdsWithin] with u hu hne v hv
  obtain ⟨w,hw,hh⟩ := h.residual hr' hu (left_mem_Icc.mpr zero_le_one) z v
  simp only [line,sub_zero,one_smul] at hh
  have hd : 0 < dist u r := dist_pos.mpr hne
  refine hs ⟨(u-r)⁻¹ • w,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,norm_inv,← dist_eq_norm,inv_mul_le_iff₀ hd]
    rwa [hv,mul_one,dist_comm,mul_comm (radius _ _ _)] at hw
  rw [slope_def_module,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    LinearMapClass.map_smul_of_tower,hh]
  rfl

theorem estimates :
    ∃ L : ℝ≥0, Tight.Estimates (fun u => reaction (b u) t a) L := by
  obtain ⟨L,hL⟩ := h.track
  refine ⟨L,fun _ hu => (hL.safe _ hu).origin.measurable,?_,
    fun _ hu => (hL.safe _ hu).origin.symmetric,fun _ hr => h.tight hr⟩
  simpa only [line,sub_zero,one_smul] using hL.lip _ (left_mem_Icc.mpr zero_le_one)

theorem marked (hr : r ∈ Ioo (0:ℝ) 1) : Mark (pulse b t a r) :=
  h.estimates.choose_spec.mark hr

theorem derivative : ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → ∀ᵐ z ∂μ,
    HasDerivAt (fun u => reaction (b u) t a z) (pulse b t a r z) r :=
  h.estimates.choose_spec.almost

end Regular

structure Costs (μ : Measure Ω) (b : ℝ → Modes.Sample Ω) (t : ℝ) (a : Kinetic)
    (w : Fast) (W K N δ D ξ : ℝ) : Prop where
  fixed : ∀ u ∈ Icc (0:ℝ) 1, reading μ N t (b u) 0 ∈ box D
  arc : ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
    let P := pulse b t a r
    Cumulants μ D N W ξ t a (b r) P ∧
    AtAnchor (N • tangent (reading μ N t (b r) a) (measuredShift μ N t a (b r) P a))
      w W (K/2) N (N^(-δ))

theorem Costs.orbit (h : Costs μ b t a w W K N δ D ξ) (g : Regular b t a M J C) :
    Orbit μ b t a w W K N δ D ξ := by
  refine ⟨⟨M,g.track⟩,h.fixed,?_⟩
  filter_upwards [h.arc,g.derivative (μ := μ)] with r hr hd h₀
  exact ⟨_,g.marked h₀,hd h₀,hr h₀⟩

end Critical.LinearFlow.Meter

