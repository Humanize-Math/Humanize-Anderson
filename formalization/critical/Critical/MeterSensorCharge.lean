import Critical.MeterSensorThreshold
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sensorChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance sensorChargeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sensorChargeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

variable {γ t : ℝ} {d} {p : Ends}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

theorem distant_cost (hs : d.DecisionSignals) (hsc : d.Scalable X H c)
    (hk : k ≤ endIndex) (hi : i < s.grid.k) (ht : t ∈ s.grid.arc i)
    (hscale : (h₀).RingScale hi.le ht γ L) (hfar : 32769*(w₀) < dist p.1 p.2) :
    Capped ((ν₀).restrict ((h₀).safe i)) 4 (d.liveResponse X hk hi.le ht p)
      (ringFee A γ * (3*Real.exp (c*A)*H)) := by
  obtain ⟨Y,hY,hy⟩ := hsc.supplied_price hk hi
  refine (hY.capped.mono_measure Measure.restrict_le_self).weighted (ringFee_pos A γ) ?_
  rw [ae_restrict_iff' ((h₀).safe_meas hi.le)]
  filter_upwards [hy,d.awake_supplied_reach hs hk X hi] with z hz hreach hv
  exact (distant_mark (p:=p) hk hi ht hscale (hreach hv) hfar).trans
    (mul_le_mul_of_nonneg_left (hz.trans (le_abs_self _)) (ringFee_pos A γ))

theorem twins_cost (hs : d.DecisionSignals) (hd : DecisionJets W φ m B)
    (hsc : d.Scalable X H c) (h : Regime C N θ)
    (hk : k ≤ endIndex) (hw : w ∈ Plate β J A) (hi : i < s.grid.k)
    (ht : t ∈ s.grid.arc i) (hscale : (h₀).RingScale hi.le ht γ L)
    (hθ : 0 < θ) (hts : rad k ≤ Real.exp t) {F : ℝ} (hF : nearThreshold m φ M ≤ F)
    (hr : Cubic.Warm.zone N F θ (radiusTime t) ≤ R)
    (hdep : 20*m.dependency ≤ 163850*L)
    (hR : dist p.1 p.2 ≤ 32769*(w₀) → 163850*(w₀) ≤ R) :
    let S := (h₀).safe i
    let V := d.liveResponse X hk hi.le ht p
    Capped ((twins W (Metric.closedBall p.1 R)).restrict (S ×ˢ S)) 4
      (fun z => V z.1 - V z.2)
      (ringFee A γ * (3*Real.exp (c*A)*H+3*Real.exp (c*A)*H)) := by
  intro S V
  let U := Metric.closedBall p.1 R
  let μ := twins W U
  have hm₀ := (OffBall.rawInfo W U).le
  have h₁ := Twin.first ν₀ hm₀
  have h₂ := Twin.second ν₀ hm₀
  obtain ⟨Y,hY,hy⟩ := hsc.supplied_price hk hi
  have hy' : Bound μ 4 (fun z => Y z.1 + Y z.2)
      (3*Real.exp (c*A)*H+3*Real.exp (c*A)*H) :=
    (hY.lift _ h₁).add (hY.lift _ h₂) (by decide)
  refine (hy'.capped.mono_measure Measure.restrict_le_self).weighted (ringFee_pos A γ) ?_
  rw [ae_restrict_iff' (((h₀).safe_meas hi.le).prod ((h₀).safe_meas hi.le))]
  have hl := d.awake_supplied_reach hs hk X hi
  have hm' := h₁.quasiMeasurePreserving.ae (hy.and hl)
  have hn' := h₂.quasiMeasurePreserving.ae (hy.and hl)
  by_cases he : dist p.1 p.2 ≤ 32769*(w₀)
  · have hrt : Real.sqrt (radiusTime t) = Real.exp t :=
      Real.sqrt_sq (Real.exp_pos _).le
    have hq : s.grid.t i ≤ radiusTime t := by
      have hh := (s.grid.onArc hi.le ht).before
      change s.grid.t i ≤ RealAxis.HeatSymbol.time (-t) at hh
      rw [RealAxis.HeatSymbol.time,neg_neg] at hh
      exact hh
    have hv : (20*m.dependency)*A*Real.sqrt (radiusTime t) ≤ R := by
      rw [hrt]
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdep s.pos.le) (Real.exp_pos _).le) ?_
      refine le_trans ?_ (hR he)
      exact le_of_eq (by ring)
    filter_upwards [hm',hn',d.supplied_local hd h hθ hk X hw hi (hts.trans_eq hrt.symm)
      hq hF hr hv p.1]
      with z hq hf hz hv
    refine (local_pair hk hi ht hscale (hR he) he hz.1 (hz.2 hv.1 hv.2)).trans
      (mul_le_mul_of_nonneg_left ?_ (ringFee_pos A γ))
    exact le_trans (by linarith only [hq.1,hf.1,norm_nonneg (kinetic (forward (r₀) w.2.1.2.1 X).2.1)])
      (show Y z.1 + Y z.2 ≤ ‖Y z.1 + Y z.2‖ from le_abs_self _)
  filter_upwards [hm',hn'] with z hq hf hv
  have hx := lt_of_not_ge he
  refine (norm_sub_le _ _).trans ((add_le_add
    (distant_mark hk hi ht hscale (hq.2 hv.1) hx)
    (distant_mark hk hi ht hscale (hf.2 hv.2) hx)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((add_le_add hq.1 hf.1).trans (le_abs_self _)) (ringFee_pos A γ)

end Board
end Gauge
end Critical.Shield.Method.Vary
