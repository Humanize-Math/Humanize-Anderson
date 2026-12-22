import Critical.MeterSensorCharge
import Critical.MeterSensorShared
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterInnerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Even.Pieces Room

def focusRatio (m : Method q.setup) :=
  max 1 (max (20*m.dependency) ((54000+2*(2*historyExponent m+60))/(open_focused q).choose))

theorem focusRatio_ge (m : Method q.setup) :
    1 ≤ focusRatio m ∧ 20*m.dependency ≤ 163850*focusRatio m ∧
    54000+2*(2*historyExponent m+60) ≤ (open_focused q).choose * focusRatio m := by
  have hp : 1 ≤ focusRatio m := le_max_left _ _
  refine ⟨hp,?_,?_⟩
  · have hh : 20*m.dependency ≤ focusRatio m := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [hp,hh]
  · exact (div_le_iff₀' (open_focused q).choose_spec.1).mp
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The remaining replacement estimates concern the linear neighbourhood only. -/
structure InnerWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    [StandardBorelSpace Ω] (S : Set (ℕ → Ω)) (X : (ℕ → Ω) → ℂ) (p : Ends)
    (N θ c d s A R₀ : ℝ) : Prop where
  long : ∀ R ≥ zone N d θ s, R < R₀ → 2*R ≤ dist p.1 p.2 →
    Capped ((ν₀).restrict S) 4 X (A * Cubic.Warm.loss N c d s R)
  diagonal : ∀ R ≥ zone N d θ s, R < R₀ →
    Capped ((twins W (Metric.closedBall p.1 R)).restrict (S ×ˢ S)) 4
      (fun z => X z.1 - X z.2) (A * Cubic.Warm.loss N c d s R/4)

def InnerTests (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' D₁ : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, dist p.1 p.2 ≤ D₁*A*Real.exp b →
        InnerWindow W ((h₀).safe l) (d.liveResponse X (lagged hj) h₁ hx p)
        p N θ c d' (radiusTime b) (insertionRate N*g^2*H/(radiusTime b)^3/4) (D₁*A*Real.exp b)


variable {d} {c F γ : ℝ}

theorem InnerTests.paired {hj : j < endIndex}
    (h : d.InnerTests X hj w.2.1.2.1 H c F (163850*L))
    (hdep : 20*m.dependency ≤ 163850*L)
    (hs : d.DecisionSignals) (hd : DecisionJets W φ m B)
    (hr : Regime C N θ) (hθ : 0 < θ) (hF : nearThreshold m φ M ≤ F)
    (hu : β ≤ 1/100000000) (hw : w ∈ Plate β J A)
    (hsc : d.Scalable X H (2*historyExponent m+60))
    (hc : 54000+2*(2*historyExponent m+60) ≤ γ)
    (hf : ∀ {l} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l), t ≤ -A/100 →
      (h₀).RingScale hl.le ht γ L) (hh : 0 ≤ H) :
    d.PairedTests X hj w.2.1.2.1 H c F := by
  intro l hl t hx h₂ h₁ p
  have ha := d.fit.positive.le.trans d.fit.low
  obtain ⟨_,_,hg,_⟩ := Room.unmarked_strength hw ha
  have ht : radiusTime t ≤ 1 := by
    have hu := (h₀).observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  have hb : t ≤ -A/100 := le_trans h₂.2 (by linarith only [d.radius_upper hj])
  have hi := before_finish s h₁ hx hb hu
  have hscale := hf hi hx hb
  have hcost := ringFee_price ha hc hh
  have he := (exclusion_rates (c:=c) (d:=F) d.fit.positive.le d.fit.low hg
    (Alarm.Mass.pos t) ht hh).2
  have hpos : 0 < L*A*Real.exp t := hscale.positive
  have ht₀ : rad (j-1) ≤ Real.exp t :=
    (d.fit.site_le hr (Nat.sub_le _ _) hj.le).trans
      ((Real.exp_log (d.fit.pos hj.le)).symm.le.trans (Real.exp_le_exp.mpr h₂.1))
  have hdist (hp : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t)) :
      dist p.1 p.2 ≤ 163850*L*A*Real.exp t := by linarith only [hp,hpos]
  constructor
  · intro R hR hx'
    by_cases hnear : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t)
    · exact (h l hl t hx h₂ p (hdist hnear)).long R hR
        (by linarith only [hnear,hpos,hx']) hx'
    have hm := distant_cost hs hsc (lagged hj) hi hx hscale
      (p:=p) (lt_of_not_ge hnear)
    refine hm.mono (le_trans ?_ (he R))
    refine le_trans ?_ (le_trans hcost ?_)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (ringFee_pos _ _)
    · linarith only [mul_nonneg (Real.exp_pos (-320*A)).le hh]
  · intro R hR
    by_cases hnear : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t) ∧ R < 163850*L*A*Real.exp t
    · exact (h l hl t hx h₂ p (hdist hnear.1)).diagonal R hR hnear.2
    have hm := twins_cost hs hd hsc hr (lagged hj) hw hi hx hscale hθ ht₀ hF hR
      hdep (p:=p) (fun hp => by
        have h₃ := le_of_not_gt (fun h' => hnear ⟨hp,h'⟩)
        linarith only [h₃])
    exact hm.mono (hcost.trans (div_le_div_of_nonneg_right (he R) (by norm_num)))

end Board
end Gauge
end Critical.Shield.Method.Vary
