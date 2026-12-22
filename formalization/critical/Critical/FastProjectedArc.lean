import Critical.FastCurveCosts
import Critical.FastMarked

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 530000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastcurvecostsFastMarkedSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Coordinates GridLine
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {β D₀ H C W K N δ D ξ : ℝ}
  {j i k : ℕ} {l y : Record.Box} {b : ℝ → Modes.Sample Ω}

private theorem closed_reading {f : ℝ → Fast} (hf : ContinuousOn f (Icc 0 1))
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

def arcWeight (N : ℝ) (j : ℕ) (l y : Record.Box) (k : ℕ) :=
  GridLine.part k * Secant.weight N (Record.Box.clock j y - Record.Box.clock j l)
    (y.coordinates-l.coordinates)

def ProjectedArc (μ : Measure Ω) (b : ℝ → Modes.Sample Ω) (t : ℝ)
    (j : ℕ) (l y : Record.Box) (k i : ℕ) (K N δ D ξ : ℝ) : Prop :=
  ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
    let a := anchor l y k i
    let P := pulse b t a r
    let W := arcWeight N j l y k
    Cumulants μ D N W ξ t a (b r) P ∧
    (0 < W → Nonempty (Linearized (bare N j l y k i r) (deriv (bare N j l y k i) r)
      (reading μ N t (b r) a) (measuredShift μ N t a (b r) P a)
      a W (K/2) N (N^(-δ))))

theorem ProjectedArc.costs (h : ProjectedArc μ b t j l y k i K N δ D ξ)
    (g : Regular b t (anchor l y k i) M H C) (hn : 0 < N)
    (e : Trajectory.Body.Link.Ends β D₀ j l y) {T : ℝ}
    (m : Trajectory.Body.Link.Window D₀ T (scale j)) (hb : β ≤ 1) (hi : i < k) :
    Costs μ b t (anchor l y k i)
      (part k • Secant.normalize N (Record.Box.clock j y - Record.Box.clock j l)
        (y.coordinates-l.coordinates)) (arcWeight N j l y k) K N δ D ξ := by
  constructor
  · have hc : ContinuousOn (fun u => reading μ N t (b u) 0) (Icc 0 1) := by
      obtain ⟨_,hg⟩ := g.track
      obtain ⟨L,hL⟩ := raw_lip (V := fun u => ordinary (b u) t (line (anchor l y k i) 1)) μ N 0
        (hg.rows (right_mem_Icc.mpr zero_le_one))
      simp only [line,sub_self,zero_smul] at hL
      exact hL.continuousOn
    apply closed_reading hc
    filter_upwards [h] with r hr h₀
    exact ((hr h₀).1.change (g.safe _ (Ioo_subset_Icc_self h₀)) (g.marked h₀) hn).fixed
  filter_upwards [h] with r hr h₀
  refine ⟨(hr h₀).1,?_⟩
  have hw : 0 ≤ arcWeight N j l y k := by unfold arcWeight part Secant.weight; positivity
  rcases hw.eq_or_lt with hz | hp
  · exact degenerate ((hr h₀).1.change (g.safe _ (Ioo_subset_Icc_self h₀)) (g.marked h₀) hn)
      hn rfl hz.symm
  exact ((hr h₀).2 hp).some.measured hn hw e m hb hi h₀

end Critical.LinearFlow.Meter

