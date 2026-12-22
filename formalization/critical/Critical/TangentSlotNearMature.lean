import Critical.TangentSlotNearBudgetLive
import Critical.TangentSlotNearLive
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearMatureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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

local instance slotNearMatureSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearMatureBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

def EarlierBudget (X : TangentV) (hj : j < endIndex) (H η : ℝ) : Prop :=
  let i := j-(pdepth θ 32+1)
  let hi := (Nat.sub_le _ _ : i ≤ j).trans hj.le
  ∀ p : Ends, Capped ((ν₀).restrict ((h₀).safe (indices i))) 128
    (fun z => Reading.report (d.site hi).positive (d.current hi (lagged hj) X z) p)
    (Real.exp (η*N^(θ/2))*H)

/-- The quiet comparison farther up the mesh depends on just one absolute
moment at the earlier radius. The allowed growth is smaller than the
spatial decay already earned by the separation condition. -/
theorem mature_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (a : LensCharges q)
    (hθ : 0 < θ) (c D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A M J F C H g ρ : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M),
      DecisionJets W φ m B → d.DecisionSignals → Regime C N θ → w ∈ Plate β J A →
      1 ≤ g*A → 0 < H → 1 ≤ F → nearThreshold m φ M ≤ F → ρ ≤ a.κ/6000 →
      ∀ {X : TangentV} {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A θ,
      pdepth θ 32 < j → d.Scalable X H c → d.EarlierBudget X hj H (a.κ/12000) →
      d.SilentTests X hj g H ρ F D := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (guard_ready q Ω a c D)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (switch_ready W φ m B)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop (2*φ.radius),
    eventually_ge_atTop m.d.φ.radius,eventually_ge_atTop m.dependency,
    eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (2*D),eventually_ge_atTop (200*Real.pi),
    transfer_budget a hθ (biasSteps θ) c]
    with N hn₀ hn₁ hn hN hφ hm ha hB hD hπ hc A M J F C H g ρ w s d hd hs h hw
      hg hH hF hF' hρ X j hj hj' hv ht
  intro l hl t hx hu hl₁ p hp
  let i := j-(pdepth θ 32+1)
  have hij := Nat.sub_le j (pdepth θ 32+1)
  have hi := hij.trans hj.le
  have hn' := d.fit.low
  have hr := h₁' A (hn₁.trans hn') s
  have hβ : 1/β ≤ Real.exp A := (hN.trans hn').trans (by linarith only [Real.add_one_le_exp A])
  obtain ⟨hl',hi',he,hgap,hb,hb',hu'⟩ := d.old_lag h hj hj' (i:=i) rfl hij hl hu
  have hA := hn.trans hn'
  have ha' := s.pos
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right (hD.trans hn') ha'.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hs' := hu.2.trans (d.radius_upper hj)
    have hπ' := hπ.trans hn'
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [hs',ha']),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hs',Real.add_one_le_exp (-t)]
  have hs₀ : (d.site hi).S⁻¹ ≤ Real.exp A^6 := by
    have hh := s.scheduled d.fit d.small hi
    have hh' := hr.2.2 d.room.self_of_nhds hh.bound hh.arc
    change (RealAxis.HeatSymbol.time (-(Real.log (Tangent.Radii.radius N A θ i))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start
  let Y := Real.exp (a.κ/12000*N^(θ/2))*H
  have hY : H ≤ Y := by
    have := a.hκ
    exact le_mul_of_one_le_left hH.le (Real.one_le_exp_iff.mpr (by positivity))
  have hm' := hH.le.trans hY
  have hrow : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict
      (d.room.self_of_nhds.safe (level s N θ i))) (d.current hi (lagged hj) X)
      (d.site hi).positive Y :=
    ⟨d.live_measurable hi (lagged hj) X,hm',ht⟩
  let V := d.testedMark X (lagged hj) hl₁ hx p
  let Q := d.calm (nearFace s N θ j) l p.1 t
  let pay := insertionRate N*g^2*H/(radiusTime t)^3/8
  have prove (R : ℝ) (hz : Cubic.Warm.zone N F θ (radiusTime t) ≤ R)
      (hr' : R < D*A*Real.exp t) :
      (2*R ≤ dist p.1 p.2 → Capped ((Seed.product P : Measure (ℕ → Ω)).restrict Q) 4 V
        (pay*Cubic.Warm.loss N ρ F (radiusTime t) R)) ∧
      Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
        (pay*Cubic.Warm.loss N ρ F (radiusTime t) R/4) := by
    have hR := narrow_zone hθ (Real.exp_pos t) hn hF hz
    have hR' : R ≤ A^3*Real.exp t := by linarith only [hR,Real.exp_pos t,hr',hd']
    have hv' := h₀' A (hn₀.trans hn') d hr (ha.trans hn') hi (lagged hj) hv hH hY hrow
      hgap hR hr'.le
    have he' := d.near_clear hd hs h hθ (Nat.sub_le j 1) X hw hj hl.1 hl' hu.1 hx hF'
      hz hR' ((hB.trans hn').trans (le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0)))
      (hφ.trans hn') (hm.trans hn') (ha.trans hn') p.1
    rw [he] at he'
    obtain ⟨hq,hq'⟩ := d.live_mix hd hs h hθ hi (lagged hj) hv hH hr hβ hw hi' hl₁
      hx hsmall hu' hF' hz a hb hv' p (hp.trans hd') (he'.mono fun _ hz h₁ h₂ v h' =>
        (hz h₁.1 h₂.1 h₁.2 h₂.2 v h').1)
    have hs'' : (d.site hi).S ≤ Real.exp t^2 := by linarith only [hb,(d.site hi).positive]
    have hq₀ := hc hn hn' d.fit.high hg hH.le (d.site hi).positive hsmall.1 hs'' hs₀ hb'
      hm' le_rfl hF hρ hz
    change transferCost a A c H (d.site hi).S t Y R ≤ pay*Cubic.Warm.loss N ρ F (radiusTime t) R/8 at hq₀
    unfold Q
    rw [he]
    refine ⟨fun hxy => (hq hxy).mono ?_,hq'.mono ?_⟩
    · have hq₁ := (hq hxy).pos
      linarith only [hq₀,hq₁]
    linarith only [hq₀]
  exact ⟨fun R hz hr' => (prove R hz hr').1,fun R hz hr' => (prove R hz hr').2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
