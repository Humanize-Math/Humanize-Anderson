import PaperAlignment.ShapeSolveEnds
import PaperAlignment.ShapeChordPolyActual
import PaperAlignment.ShapeReadPoint
import PaperAlignment.ShapeFourthSum
import PaperAlignment.ShapeAlarmCubicFinal

noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000


namespace Sweep
open Trajectory
local instance readInitialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : ℝ}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {F : ShapeGauges W φ ψ m D L}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1
open Tangent Tangent.Radii Gauge.Shot ShapeGauges
open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "Op" => UnitTorusOperator
variable {τ α H : ℝ} {w : Place}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable [StandardBorelSpace Ω] [Nonempty Ω]
open Gauge MeanPath Alarm
variable {J R M : ℝ} {h : w.1 ∈ Icc (0:ℝ) 1}

open Tangent.Match.ShapeSolve

theorem initial_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ C in atTop, ∀ᶠ K in atTop, ∀ τ M, InitialRows W φ ψ m B J C K τ M := by
  obtain ⟨K₀,hK₀,hbox⟩ := first_box W φ ψ m B J hu
  filter_upwards [paired_first W φ ψ m B J hu,eventually_ge_atTop (24:ℝ)] with C hpt hC
  filter_upwards [segment_entry W φ ψ m hprof B J hu,eventually_ge_atTop K₀] with K hentry hK
  have hk := hK₀.le.trans hK
  intro τ M
  unfold InitialRows
  filter_upwards [hentry,hbox K hK,segment_partials W φ ψ m hprof B J hu,hpt K hk,
    first_mean_price W φ ψ m B J hu hk,first_cubic W φ ψ m hprof B J hu hk]
    with L he hb hp ht hm hc
  intro F r₀ x d hr hg hq hw ha hv g d₀ p
  have hv' := hv.trans (Real.exp_le_exp.mpr (show -100*L ≤ -L by linarith only [hr.ready.large]))
  refine ⟨he d.room d.fit (upperValue d) hw hq ha hv,?_⟩
  intro a b Y hy
  have h₀ := (hb d.room d.fit (upperValue d) hw hq ha hv' a b Y hy.variance hy.kinetic hy.mass).1
  refine ⟨(hp d.room d.fit (upperValue d) hw hq ha hv).2 C hC,?_,?_,?_⟩
  · exact ht d.room d.fit (upperValue d) (upperValue_zero d) hw ha p rfl rfl a b Y
      h₀ hy.variance hy.kinetic
  · exact hm d.room d.fit (upperValue d) hw hq ha hv' a b Y h₀ hy.variance hy.kinetic hy.matrix
  · exact hc d.room d.fit (upperValue d) hw ha hv a b Y h₀ hy.variance hy.kinetic

end Sweep
end Critical.Shape
end
