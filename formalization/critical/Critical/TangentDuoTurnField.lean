import Critical.TangentDuoPlateFinal
import Critical.TangentDuoTurnChain
import Critical.TransitArcGreenEvent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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



variable {h : s.Room w} {D₀ : ℝ}


open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
local notation "PT" => UnitTorus × UnitTorus

/-- Terminal pulse bounds, one fixed scale at a time. -/
def GradientPlates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
    (h : s.Room (-A,x,0)) {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
    t ≤ -β*A → l = s.grid.firstFace t → Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
    h.TerminalPolynomial (h.contact hl ht) l (frozenExponent q m.H K)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_scale_price {σ : ℝ} (hn : 1 ≤ N) (hs : 0 ≤ σ) :
    N^(1/50:ℝ)*σ ≤ duoScale N σ := by
  unfold duoScale Tangent.Origin.root
  rw [←Real.rpow_mul_natCast (zero_le_one.trans hn)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) hs

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_opening_size {x : State} (d : Board s (-A,x,0) N θ M)
    (p : FlatBoard d.room.self_of_nhds θ D₀)
    {σ r v : ℝ} {b : ℝ → State} {L : Coordinates.Kinetic}
    (hJ : 0 ≤ J) (hN : 64 ≤ N) (h₂ : 64*(J+40) ≤ Tangent.Origin.root N)
    (hg : 0 < x.2.1) (hσ : 0 < σ) (hm : cellMassSpeed A N J σ b r)
    (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*v| ≤ 800/Real.sqrt N) :
    let e := arcDirection b r v (σ • L)
    let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
    shortSize s (forward (Tangent.Radii.radius A A θ 0) x.2.1 X) ≤ A^9*(N^(1/50:ℝ)*σ) := by
  intro e X
  let H := N^(1/50:ℝ)*σ
  have hH : σ ≤ H := le_mul_of_one_le_left hσ.le
    (Real.one_le_rpow (by linarith only [hN]) (by norm_num))
  have hfwd : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  rw [hfwd]
  have hx := (d.compensate_arc hσ hm hL hl hJ h₂).2.2
  have h₁ := s.scheduled d.fit d.small (Nat.zero_le (Tangent.Radii.count N A θ))
  have ht : s.startTime ≤ (Tangent.Radii.radius N A θ 0)^2 := by
    have hu := (s.grid.onArc h₁.bound h₁.arc).before
    change s.grid.t _ ≤ RealAxis.HeatSymbol.time (-Real.log (Tangent.Radii.radius N A θ 0)) at hu
    rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos (Nat.zero_le _))] at hu
    exact s.grid.start.ge.trans ((s.grid.increasing (Nat.zero_le _) h₁.bound).trans hu)
  simp only [Readings.size,compensation,Tangent.expense,abs_zero,zero_mul,zero_add,abs_norm,
    abs_mul,abs_of_nonneg (sq_nonneg (Tangent.Radii.radius N A θ 0)),abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
  have h₃ : duoScale N σ ≤ A^9*H := by
    have hn : 1 ≤ N := by linarith only [hN]
    unfold duoScale Tangent.Origin.root
    rw [←Real.rpow_mul_natCast (zero_le_one.trans hn)]
    refine mul_le_mul ?_ hH hσ.le (pow_nonneg s.pos.le _)
    refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans hn) d.fit.low 9)
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1/100:ℝ)*(10:ℕ) ≤ ((9:ℕ):ℝ))
  refine le_trans ?_ h₃
  change ‖(0:ℝ)‖ + s.startTime*‖e.1‖ + ‖e.2.1‖ + ‖e.2.2‖ ≤ duoScale N σ
  rw [norm_zero,zero_add,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [hx,mul_le_mul_of_nonneg_right ht (abs_nonneg e.1),abs_nonneg e.2.1]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem SensorSetup.turn_clipping {u : ℝ} (g : SensorSetup W φ m B K u) :
    Clipping W φ (256*(((frozenExponent q m.H K+60)+1)+11)+10) B := by
  obtain ⟨T,ht⟩ := g.restart
  have he : 256*(((frozenExponent q m.H K+60)+1)+11)+10 ≤ 256*((u+1)+2) := by
    linarith only [g.large']
  exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add he (le_refl 1))) i.length_pos.le))⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem SensorSetup.turn_margin {u : ℝ} (g : SensorSetup W φ m B K u) :
    256*((frozenExponent q m.H K+1)+2)+1 ≤ 256*((u+1)+2) ∧
    256*((frozenExponent q m.H K+1)+2)+1 ≤ 8*(plateDepth (frozenExponent q m.H K)).val := by
  constructor
  · linarith only [g.large']
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) _) (by norm_num : (0:ℝ) ≤ 8))
    linarith only [frozenExponent_nonneg m K]

end Board
end Gauge
end Critical.Shield.Method.Vary
