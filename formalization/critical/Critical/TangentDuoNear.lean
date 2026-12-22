import Critical.TangentDuoFocus

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTerminalNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}


open Board
def TerminalCells (X : Column) (v : Input) (N σ c F L : ℝ) : Prop :=
  ∀ k < endIndex, ∀ l ∈ Set.Icc (indices k) (indices (k+1)), ∀ (hl : l < s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc l), t ∈ Set.Icc (rtime k) (rtime (k+1)) →
    t ∈ Set.Ico (-A/100) (-β*A) →
      TerminalInner W (h₀.safe l)
        (h₀.terminalLive hl.le ht v ((b.terminalMotion k X).response l)
          (Shot.factor A (r₀) x.2.1 X)) N c F (radiusTime t) (duoScale N σ) (L*A*Real.exp t)

theorem terminal_cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh : 100 ≤ m.H)
    (hd : DecisionJets W φ m B) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀)
      {N c F σ : ℝ}, 1 ≤ N → N ≤ A → 0 ≤ duoScale N σ → ‖x.2.1‖ ≤ 1 →
      ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*duoScale N σ →
      |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ duoScale N σ →
      b.TerminalCells X v N σ c F (163850*focusRatio m) →
      b.TerminalStrip X v N σ c F := by
  filter_upwards [Room.terminal_rings W φ m B,Room.coord_small (W:=W) (B:=B) φ m,
    Board.terminal_jet W φ m B hp hh,annularGain_large 64,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (2*m.d.φ.radius)]
    with A hr hc hjet hg hφ hm
  intro s x h θ D₀ b N c F σ hn hA hH h₁ X v hv ha hinner k hk l hl hl' t ht ht' hy
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have hi : l < s.grid.k := by
    by_contra! hle
    have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    exact (not_le.mpr hy.2) (he.ge.trans ((s.grid.logPoint_mono hle).trans ht.1))
  let H := duoScale N σ
  let L := Real.exp ((2*historyExponent m+60)*A)*H
  let U := (b.terminalMotion k X).response l
  let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
  have hb : ‖v‖ ≤ L :=
    hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [historyExponent_nonneg m]) s.pos.le)) hH)
  have hM := hjet h b.room (by change A/2 ≤ -(-A);linarith only [s.pos]) h₁ v hv l hl'
  have hU : Capped (ν₀) 128 (fun z => a • U z) L :=
    b.terminal_scaled k X hl' (hc h heps _ _ hl') hg ha
  have hcost : Capped (ν₀) 128 (h.correctedJet U a l v)
      (2*Real.exp ((2*historyExponent m+60)*A)*H) := by
    obtain ⟨Y,hY,hy⟩ := hM
    obtain ⟨Z,hZ,hz⟩ := hU
    refine ⟨_,(hY.add hZ (by decide)).mono (by change L+L ≤ _; unfold L; exact le_of_eq (by ring)),?_⟩
    filter_upwards [hy,hz] with z hY hZ
    have he (T : UnitTorusOperator) : (a:ℂ) • T = a • T := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    change ‖h.tangentJet l z v‖ ≤ Y z at hY
    change ‖a • U z‖ ≤ Z z at hZ
    simp only [Room.correctedJet,he]
    exact (norm_sub_le _ _).trans (add_le_add hY hZ)
  obtain ⟨hpos,hdep,hγ⟩ := focusRatio_ge m
  exact b.terminal_focused hd k X (neg_neg A).ge hi hl.1 hφ hm ht
    (hr.2 h hi ht hy.2.le) hpos hdep hγ hH hb hcost hn hA (hinner k hk l hl hi ht ht' hy)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
