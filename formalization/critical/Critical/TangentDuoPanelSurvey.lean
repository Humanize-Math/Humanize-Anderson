import Critical.TangentDuoRouteResult
import Critical.TangentDuoPanelGeometry
import Critical.SpatialRestartMacroDuty
import Critical.SpatialRestartSlabFirst
import Critical.AnnulusBallMesh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelSurveyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelSurveySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelSurveyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Alarm.OffBall
variable {χ u₀ : ℝ} {n o : ℕ}

/-- The single exceptional set for the whole late trajectory comes from the
cloud event at the last admissible face. -/
structure PanelSurvey (h : s.Room w) (o n : ℕ) (u₀ χ c : ℝ) (E : Set (ℕ → Ω)) : Prop where
  measurable : MeasurableSet E
  tail : (ν₀).real E ≤ Real.exp (-256*((c+11)*A))
  compact : ∀ z, z ∉ E → Cloud.CompactPast s.grid (fun r => h.frozenMask r z)
    (s.grid.firstFace (-β*A)) n o A
  active : ∀ l < s.grid.k, s.grid.t (l+1) ≤ A^o*s.grid.t 0 →
    ∀ i, (ν₀).real (h.frozenCell l i) ≤ Real.exp (-(1/50)*A)
  cells : h.FrozenCells (s.grid.firstFace (-β*A)) χ (256*((u₀+1)+2))

theorem panel_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : 0 ≤ c) (hu : 0 ≤ u₀)
    (h₁ : Clipping W φ (256*((c+1)+11)+10) B) (h₂ : Clipping W φ (256*((u₀+1)+2)) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0, ∀ o : ℕ, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)}
      {θ D₀ : ℝ} (_b : FlatBoard h θ D₀),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      PanelSurvey h o n u₀ χ c
        (toMeasurable (Seed.product P : Measure (ℕ → Ω))
          (h.cloud (s.grid.firstFace (-β*A)) n o)) := by
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (late_survey W φ m hB family (by positivity) h₁ hT hh hδ hβ hg),
    ht.eventually (crop_rolling W φ m hB family (by positivity) h₂ hT hh hδ hβ),
    ht.eventually (late_activation_sharp W φ m hB family hT hh hδ hβ hg)] with R h₃ h₄ h₅
  filter_upwards [h₃,h₄,h₅] with J h₆ h₇ h₈
  obtain ⟨n,hn,h₆⟩ := h₆
  obtain ⟨χ,hχ,h₇⟩ := h₇
  refine ⟨n,hn,χ,hχ,?_⟩
  intro o
  filter_upwards [h₆ o,h₇,h₈,terminal_exp_poly 1 (o+1) zero_lt_one] with A hscan hcrop hact hpoly s x h θ D₀ b hx hy hmask
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have hq := s.grid.first_spec he₀ hstop.ge
  have p' : s.Shot (-β*A) := ⟨hq.1,hq.2⟩
  have htop : -A/100 ≤ -β*A := by
    linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
  have hb : (-A,x,(0:State)) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one _).le,hx⟩
  have hprob := hscan s p' h hb htop (terminal_duty hy) b.room
  refine ⟨measurableSet_toMeasurable _ _,?_,?_,?_,?_⟩
  · rw [Measure.real,measure_toMeasurable]
    refine hprob.trans (Real.exp_le_exp.mpr ?_)
    linarith only [s.pos]
  · intro z hz
    have hu : Cloud.CompactPast s.grid (fun r => h.mask r z)
        (s.grid.firstFace (-β*A)) n o A :=
      Classical.byContradiction fun ht => hz (subset_toMeasurable _ _ ht)
    intro j hj hj' y
    obtain ⟨p,hp,hp'⟩ := hu j hj hj' y
    refine ⟨p,hp,?_⟩
    intro l hl he v hv hw
    refine hp' l hl he v hv ?_
    change h.mask l z v ≠ 0
    rw [hmask l (hl.trans hj') z]
    exact hw
  · intro l hl hh i
    have hz : s.Shot (-A/100) :=
      (s.flat_shot b.grid 0).discounted_shot hβ le_rfl (by linarith only [s.pos]) b.terminal_first.le
    have hv : -A/100 ≤ -β*(-(-A,x,(0:State)).1) := by
      change -A/100 ≤ -β*(- -A)
      rwa [neg_neg]
    have hu : s.BeforeShot (-A,x,0) (-A/100) (2*R) :=
      fun j hj t hx ht => terminal_duty hy j hj t hx (ht.trans_le htop)
    have hactive := hact s hz h hb hu b.room (h.before_cells hv)
    have hl' : l < s.grid.firstFace (-A/100) := by
      by_contra! hle
      have hp : A^(o+1) ≤ Real.exp A := by simpa only [one_mul] using hpoly
      have hl₀ : A^(o+1)*s.grid.t 0 ≤ s.grid.t (l+1) :=
        terminal_duty_room hp hl (s.grid.arc_right l)
          (hz.arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hle)))
      exact not_lt.mpr (hl₀.trans hh)
        (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ b.grid.fit.positive (Nat.lt_succ_self _)) (s.grid.pos _))
    rw [h.frozenCell_eq,← funext (hmask l hl),←h.alarmCell_eq,Room.alarmCell,m.readMask_real]
    refine (hactive l hl' i).trans (Real.exp_le_exp.mpr ?_)
    linarith only [s.pos]
  · specialize hcrop s (w:=(-A,x,0)) p'
    rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at hcrop
    have hp := hcrop s h hb rfl le_rfl (terminal_duty hy)
    intro j hj hh
    rw [←funext (hmask j (hj.trans_le p'.bound))]
    exact hp j hj hh

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_buffer (m : Method q.setup) (φ : UnitTorusMollifier) (hχ : 0 < χ) :
    ∀ᶠ A in atTop, ∀ {θ D₀ : ℝ} {s : Gauge W φ m B A} {w : Input}
      {h : s.Room w} (b : FlatBoard h θ D₀) {i l : ℕ}, l ∈ b.faces i →
        s.buffer ≤ χ*Real.sqrt (s.grid.t (l+1)) := by
  have hm := Real.tendsto_exp_atTop.comp
    (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<100))
  filter_upwards [hm.eventually (eventually_ge_atTop (2*bufferFactor m φ/χ))]
    with A he θ D₀ s w h b i l hl
  have hx : 2*bufferFactor m φ ≤ Real.exp (Real.log A/100)*χ := (div_le_iff₀ hχ).mp he
  have hu : Real.log (Tangent.Radii.radius A A θ 0) ≤ s.grid.logPoint (l+1) :=
    (b.grid.first_after b.grid.fit).trans ((b.grid.ordered (Nat.zero_le i)).trans
      ((s.flat_shot b.grid i).arc.2.trans
        (s.grid.logPoint_mono (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))))
  have hl' : l+1 ≤ s.grid.k := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (i+1)).bound
  rw [Mesh.logPoint,min_eq_left hl'] at hu
  have ht := (Real.log_le_log_iff (b.grid.fit.pos (Nat.zero_le _)) (Real.sqrt_pos.mpr
    (s.grid.pos _))).mp hu
  refine (buffer_small s (lt_of_lt_of_le (Nat.succ_pos _) hl')).trans ?_
  refine le_trans (b:=χ*(Real.exp (-A + Real.log A/100)/2)) ?_
    (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      ((b.grid.fit.brackets (Nat.zero_le _)).1.trans ht)) hχ.le)
  · rw [Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_left hx (Real.exp_pos (-A)).le]
  · rw [b.grid.fit.time_zero]


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

