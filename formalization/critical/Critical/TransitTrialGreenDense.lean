import Critical.TransitArcGreenStability
import Critical.TransitTrialGreenClosed
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialGreenStabilityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1130000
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem dense_columns (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : 0 < J) (hn : 64*(2*J) < A)
    (hr : 0 < R) (hp : w ∈ Plate β J A) (hv : Through (s.rolling (-w.1) w.2.1) P y R) :
    ∃ᶠ u in 𝓝 w, s.Room u ∧ u.2.1.2.2 = w.2.1.2.2 ∧ A ≤ -u.1 ∧ ⌊-u.1⌋₊ = ⌊A⌋₊ ∧
      Trajectory.Body.Safe β (2*J) (-u.1) u.2.1 ∧
      Through (s.rolling (-u.1) u.2.1) P y (2*R) := by
  rcases hp.2.1.eq_or_lt with he|he
  · let f (t : ℝ) : Input := (-t,ramp (-w.1) w.2.1 t,w.2.2)
    have hm := hw.self_of_nhds.pos
    have hc : ContinuousAt f (-w.1) := continuousAt_id.neg.prodMk
      ((ramp_cont w.2.1 (-w.1) hm).prodMk continuousAt_const)
    have ht : Tendsto f (𝓝[<] (-w.1)) (𝓝 w) := by
      have heq : f (-w.1) = w := by simp [f,ramp_eq w.2.1 hm]
      have h' : Tendsto f (𝓝[<] (-w.1)) (𝓝 (f (-w.1))) := hc.continuousWithinAt
      rwa [heq] at h'
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [ht.eventually hw,left_plate (by positivity) hn hr he hp.2.2 hv]
      with t h₁ h₂
    exact ⟨h₁,rfl,by simpa only [f,neg_neg] using h₂⟩
  have hf := (Nat.floor_eq_iff (s.pos.le.trans hp.1)).mpr ⟨(Nat.floor_le s.pos.le).trans hp.1,he⟩
  intro hf'
  obtain ⟨hh₀,h₁⟩ := (hw.and hf').self_of_nhds
  refine h₁ ⟨hh₀,rfl,hp.1,hf,hp.2.2,?_⟩
  intro i hi t ht ht'
  exact (hv i hi t ht ht').trans (mul_le_mul_of_nonneg_right (by linarith only [hr])
    (s.rolling (-w.1) w.2.1).i.variance_pos.le)

theorem trial_stability (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (g : Green.Scheme β heatCost) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ {ρ c : ℝ}, 256*(c+2)+1 ≤ 8*ζ₀.val →
        ρ + s.buffer ≤ Tangent.Radii.radius N A θ j/A^12 →
        s.startTime ≤ (Tangent.Radii.radius N A θ j/A^10)^2 →
        d.PressureStability hj g.κ ρ c 24 := by
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (ht.eventually (physical_columns W φ m hb hf hc hT hh hδ hu)),
    eventually_gt_atTop (0:ℝ)] with R hR hR'
  filter_upwards [ht.eventually hR,eventually_gt_atTop (0:ℝ)] with J hJ hJ'
  obtain ⟨D,hD,hcol⟩ := hJ
  obtain ⟨A₀,hA⟩ := eventually_atTop.mp (hcol.and (hg.and (Gauge.account W φ m B)))
  filter_upwards [pressure_from_columns W φ m B g hD,eventually_ge_atTop A₀,
    eventually_ge_atTop (16:ℝ),eventually_gt_atTop (64*(2*J))] with N hp hn hn' hnJ
  intro A θ M w s d hw hv j hj hl ht' ρ c hζ hr hτ
  apply hp d hw.1 hj hl ht' hr hτ
  have ha := hn.trans d.fit.low
  have ht₀ := d.radius_upper hj.le
  have ht₁ : Real.log (Tangent.Radii.radius N A θ j) < -β*(-w.1) := by
    have hm := hw.2.1.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [ht₀,mul_le_mul_of_nonneg_left hm q.beta.le,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,hn',d.fit.low]
  have hv' : Through (s.rolling (-w.1) w.2.1) P (Real.log (Tangent.Radii.radius N A θ j)) (2*R) :=
    fun i hi t h ht => hv i hi t h (ht.trans ht₀)
  let y := Real.log (Tangent.Radii.radius N A θ j)
  let l := d.room.self_of_nhds
  have hc' : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u, u.2.1.2.2 = w.2.1.2.2 ∧
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*A)) ∧
        ∀ z ∉ E, ColumnTest (g.contact (d.restart_level_open hj.le).le
          (s.scheduled d.fit d.small hj.le).arc) z s.startTime (Real.exp y) D := by
    have hu : ∀ᶠ u : Input in 𝓝 w, y < -β*(-u.1) :=
      (show ContinuousAt (fun u : Input => -β*(-u.1)) w by fun_prop).eventually
        (lt_mem_nhds ht₁)
    refine ((dense_columns d.room hJ' (hnJ.trans_le d.fit.low)
      (by positivity : 0 < 2*R) hw hv').and_eventually hu).mono ?_
    rintro u ⟨⟨g,he,hl',hf,hs',hv'⟩,ht'⟩
    obtain ⟨v⟩ := (hA _ (ha.trans hl')).2.1
    obtain ⟨E,hE,hp',h₀'⟩ := (hA A ha).1 g v (d.restart_level_open hj.le).le
      (s.scheduled d.fit d.small hj.le).arc hl' hf ht' hs' hv'
    refine ⟨g,he,E,hE,hp'.trans (Real.exp_le_exp.mpr ?_),h₀'⟩
    exact mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_left hl' (Spatial.Deep.depth_pos ζ₀).le) (by norm_num)
  obtain ⟨E,hE,hp',h₀'⟩ := l.column_limit ((hA A ha).2.2 s) (d.restart_level_open hj.le).le
    (s.scheduled d.fit d.small hj.le).arc (Real.exp_pos _).le hc'
  refine ⟨E,hE,(add_le_add hp' hp').trans
    (Twin.doubled_tail (hn'.trans d.fit.low) (Spatial.Deep.depth_pos ζ₀).le hζ le_rfl),?_⟩
  rw [Real.exp_log (d.fit.pos hj.le)] at h₀'
  exact h₀'

end Board
end Gauge
end Critical.Shield.Method.Vary
