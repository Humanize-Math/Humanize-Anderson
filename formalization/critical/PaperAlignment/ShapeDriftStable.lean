import PaperAlignment.ShapeDriftColumns
import PaperAlignment.ShapeDriftPressure
import PaperAlignment.ShapeSolveSupply
import PaperAlignment.ShapeRadialInward
import Critical.TransitArcGreenLate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instDriftStableLocal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical
open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
variable {θ C : ℝ}
open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match
local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}
open scoped ENNReal
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Even
variable {κ : ℝ}
open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}
open Even.Pieces
variable {n D : ℕ}
open Shot.Backheat Room Alarm.OffBall.Source
local notation "pair" => ((ℕ → Ω) × (ℕ → Ω))
local notation "site₀" => d.site (j:=j)
variable {D₁ : ℝ}
open Critical.Collar.Profile (layouts)



theorem shape_physical_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : SegmentClipping W φ ψ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ D : ℝ, 0 ≤ D ∧
      ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
        (_v : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B (-w.1)) {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
        Trajectory.Body.Safe β J (-w.1) w.2.1 →
        Through (s.rolling (-w.1) w.2.1) P t R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*(-w.1))) ∧
          ∀ z ∉ E, ColumnTest (h.contact hj ht) z s.startTime (Real.exp t) D := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hsc,hin⟩ := ((segment_peel_control W φ ψ m 2 (by norm_num) hf hb hT).and
    (segment_all_inward W φ ψ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards with J
  obtain ⟨e,he⟩ := hsc J (6*R)
  have hJ := hr J (6*R) le_rfl
  have hs := Spatial.Deep.segment_scarcity he (by norm_num) hb hf hc hT hh hK hk' hm
  obtain ⟨D,hD,h⟩ := segment_true_columns hs (by linarith only [hu])
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and h)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop M] with A ha tₛ htₛ s w h v j t hj ht hl he hy hv hp
  obtain ⟨h₁,h₂⟩ := hd _ (ha.trans hl)
  have hv := v.valid hv
  have hi := h₁ htₛ _ (record_length v.pos w.2.1) hv
  exact h₂ htₛ h v hj ht rfl hl he hy hv hi hp


theorem shape_physical_stability (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : SegmentClipping W φ ψ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (g : Green.Scheme β heatCost) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {A θ M : ℝ} {w : Input} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ {ρ c : ℝ}, 256*(c+2)+1 ≤ 8*ζ₀.val →
        ρ + s.buffer ≤ Tangent.Radii.radius N A θ j/A^12 →
        s.startTime ≤ (Tangent.Radii.radius N A θ j/A^10)^2 →
        d.PressureStability hj g.κ ρ c 24 := by
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (shape_physical_columns W φ ψ m hb hf hc hT hh hδ hu)] with R hR
  filter_upwards [ht.eventually hR] with J hJ
  obtain ⟨D,hD,hcol⟩ := hJ
  obtain ⟨A₀,hA⟩ := eventually_atTop.mp (hcol.and hg)
  filter_upwards [shape_pressure_from_columns W m B g hD,eventually_ge_atTop A₀,
    eventually_ge_atTop (16:ℝ)] with N hp hn hn'
  intro tₛ htₛ A θ M w s d hw he hv j hj hl ht' ρ c hζ hr hτ
  apply hp d hw.1 hj hl ht' hr hτ
  have ha := hn.trans d.fit.low
  obtain ⟨F⟩ := (hA _ (ha.trans hw.1)).2
  let v := F.chart tₛ htₛ
  have ht₀ := d.radius_upper hj.le
  have ht₁ : Real.log (Tangent.Radii.radius N A θ j) < -β*(-w.1) := by
    have hm := hw.2.1.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [ht₀,mul_le_mul_of_nonneg_left hm q.beta.le,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,hn',d.fit.low]
  have hv' : Through (s.rolling (-w.1) w.2.1) P (Real.log (Tangent.Radii.radius N A θ j)) (2*R) :=
    fun i hi t h ht => hv i hi t h (ht.trans ht₀)
  obtain ⟨E,hE,hp',h₀'⟩ := (hA A ha).1 htₛ d.room.self_of_nhds v (d.restart_level_open hj.le).le
    (s.scheduled d.fit d.small hj.le).arc hw.1 he ht₁ hw.2.2 hv'
  refine ⟨E,hE,(add_le_add hp' hp').trans
    (Twin.doubled_tail (hn'.trans d.fit.low) (Spatial.Deep.depth_pos ζ₀).le hζ hw.1),?_⟩
  rw [Real.exp_log (d.fit.pos hj.le)] at h₀'
  exact h₀'

end Board
end Gauge
end Critical.Shield.Method.Vary

end
