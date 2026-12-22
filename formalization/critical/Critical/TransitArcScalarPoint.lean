import Critical.TransitArcScalarPlaced
import Critical.TransitArcScalarMove
import Critical.FastProjectedArc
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

local instance arcScalarPlaceSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open scoped NNReal
open Coordinates
set_option maxHeartbeats 630000

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ≥0}
  {b : ℝ → Modes.Sample Ω} {r N W K δ D ξ J C : ℝ} {w : Fast}


private theorem point_closed {f : ℝ → Fast} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → f r ∈ box D) :
    ∀ r ∈ Icc (0:ℝ) 1, f r ∈ box D := by
  let A := Icc (0:ℝ) 1 ∩ f ⁻¹' box D
  let P := {r : ℝ | r ∈ Ioo (0:ℝ) 1 → f r ∈ box D}
  have hd : Dense P := Measure.dense_of_ae h
  have hc : IsClosed A :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc (compact D).isClosed
  have h₀ : Ioo (0:ℝ) 1 ∩ P ⊆ A := fun _ hx =>
    ⟨Ioo_subset_Icc_self hx.1,hx.2 hx.1⟩
  have h₁ : Ioo (0:ℝ) 1 ⊆ A := fun x hx =>
    closure_minimal h₀ hc (isOpen_Ioo.inter_closure ⟨hx,hd x⟩)
  have he := closure_minimal h₁ hc
  rw [closure_Ioo zero_ne_one] at he
  exact fun _ hx => (he hx).2

def PointTests (μ : Measure Ω) (b : ℝ → Modes.Sample Ω) (t : ℝ) (a : Kinetic) (w : Fast)
    (W K N δ D ξ : ℝ) : Prop :=
  ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
    let P := pulse b t a r
    ∃ (x : Kinetic) (H : ℝ), ‖(0:Kinetic)-x‖ ≤ 2*N^(-(1/2:ℝ)) ∧ Safe (b r) t x H ∧
      Cumulants μ D N W ξ t x (b r) (moved (b r) t a P x) ∧
      AtAnchor (N • tangent (reading μ N t (b r) x) (measuredShift μ N t a (b r) P x))
        w W (K/2) N (N^(-δ))

theorem PointTests.placed (h : PointTests μ b t a w W K N δ D ξ)
    (g : Regular b t a M J C) (hn : 0 < N) :
    Placed (fun u x => reading μ N t (b u) x) w W K N δ D ξ := by
  obtain ⟨_,hg⟩ := g.track
  obtain ⟨L,hL⟩ := raw_lip (V := fun u => ordinary (b u) t (line a 1)) μ N 0
    (hg.rows (right_mem_Icc.mpr zero_le_one))
  simp only [line,sub_self,zero_smul] at hL
  refine ⟨⟨L,hL⟩,?_,?_⟩
  · apply point_closed hL.continuousOn
    filter_upwards [h] with r hr h₀
    obtain ⟨x,H,_,hx,hc,_⟩ := hr h₀
    have hu := (hg.safe _ (Ioo_subset_Icc_self h₀)).origin.transport_reference hx.origin (g.marked h₀)
    exact (hc.change hx hu hn).fixed
  filter_upwards [h,g.derivative (μ:=μ)] with r hr hd h₀
  obtain ⟨x,H,ha,hx,hc,he⟩ := hr h₀
  have hp := g.marked h₀
  have hu := (hg.safe _ (Ioo_subset_Icc_self h₀)).origin.transport_reference hx.origin hp
  have hf := hg.differentiate (N:=N) hp h₀ (hd h₀) (right_mem_Icc.mpr zero_le_one)
  simp only [line,sub_self,zero_smul] at hf
  refine ⟨x,_,_,ha,hf,?_,he⟩
  rw [hx.origin.reference_shift hx.endPoint, hx.origin.reference_shift hx.origin]
  exact hc.change hx hu hn

end Critical.LinearFlow.Meter
