import Critical.SpatialRestartTiltRow

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt

variable {W : ℝ → Channels Ω} [IsFiniteMeasure μ]

theorem traces {A : Ω → ℝ} (h : Equation μ a t A W) (i j k l : I) :
    let f := fun z => port μ (W z) i j k l
    let g := fun w => part μ (W t) i j k l w + part μ (W t) k l i j w
    Trace a t (fun z => (f z).1) (fun w => (g w).1) ∧
    Trace a t (fun z => (f z).2) (fun w => (g w).2) := by
  intro f g
  have he : Integrable (1 : Ω → ℝ) μ := integrable_const _
  constructor
  · refine ((h.rows i j).value.pair_trace (h.rows k l).value he he (by simpa using he)).congr ?_
    intro w
    rw [pair_swap,add_comm]
    rfl
  · refine ((h.rows i j).double (h.rows k l)).congr ?_
    intro w
    rw [d2_swap,chain_source2 (h.rows k l) (h.rows i w) (h.rows w j),
      chain_source2 (h.rows i j) (h.rows k w) (h.rows w l),add_comm]
    rfl

variable {U M : Ω → UnitTorusOperator} {v : Trajectory.Body} {E : Set Ω}

omit [IsFiniteMeasure μ] in
theorem unchanged {W : Channels Ω} (h : Version μ V W) (i j k l w : I) :
    part μ V i j k l w = part μ W i j k l w :=
  Prod.ext (same_pair (h i j).left ((h k w).left.mul (h w l).left))
    ((h i j).binary (h k w) (h w l))

omit [IsFiniteMeasure μ] in
theorem same {W : Channels Ω} (h : Version μ V W) (i j k l : I) :
    port μ V i j k l = port μ W i j k l :=
  Prod.ext (same_pair (h i j).left (h k l).left) ((h i j).second (h k l))

def speed (f : ℝ → Column) (t : ℝ) :=
  (deriv (fun z => (f z).1) t,deriv (fun z => (f z).2) t)

structure Dynamics (a : RealAxis.HeatSymbol) (t : ℝ) (f : ℝ → Column) (g : I → Column)
    (b : Column) : Prop where
  plain : HasDerivAt (fun z => (f z).1) (speed f t).1 t
  marked : HasDerivAt (fun z => (f z).2) (speed f t).2 t
  source : HasSum (fun i => coeff a t i • g i) (speed f t - b)

theorem flow (ha : Active a t U) (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (h : Balanced μ (readings a U v E M t)) (b : i+k = j+l) :
    let Y := readings a U v E M
    Dynamics a t (fun z => port μ (Y z) i j k l) (force μ (Y t) i j k l)
      (poles μ (Y t) a t i j k l) := by
  intro Y
  obtain ⟨_,L,hl,hv,_⟩ := ha.fixed_version v he hi
  obtain ⟨hf,hg⟩ := traces hl i j k l
  have h₁ : (fun z => port μ (Y z) i j k l) = (fun z => port μ (L z) i j k l) :=
    funext fun z => same (hv z) i j k l
  rw [h₁]
  refine ⟨hf.diff.hasDerivAt,hg.diff.hasDerivAt,?_⟩
  have hx : HasSum (fun w => coeff a t w •
      (part μ (L t) i j k l w + part μ (L t) k l i j w))
      (speed (fun z => port μ (L z) i j k l) t) := hf.series.prodMk hg.series
  refine HasSum.congr_fun (hx.sub (sum h b)) ?_
  intro w
  rw [smul_sub,unchanged (hv t) i j k l w,unchanged (hv t) k l i j w,sub_sub_cancel]

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

