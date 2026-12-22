import Critical.TangentDuoClose

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTerminalLateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Each cell uses all strictly earlier macro readings. No shift of the
observation time is made on either side of a collision of endpoints. -/
def TerminalStrip (X : Column) (v : Input) (N σ c F : ℝ) : Prop :=
  ∀ k < endIndex, ∀ l ∈ Set.Icc (indices k) (indices (k+1)), ∀ (hl : l ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc l), t ∈ Set.Icc (rtime k) (rtime (k+1)) →
    t ∈ Set.Ico (-A/100) (-β*A) →
      TerminalRead h₀ hl ht v ((b.terminalMotion k X).response l)
        (Shot.factor A (r₀) x.2.1 X) N c F (duoScale N σ)

def TerminalGoal (h : s.Room (-A,x,0)) (e : State) (N σ c F a₀ : ℝ) : Prop :=
  (∀ l ≤ s.grid.firstFace (-β*A), ∀ hl : l ≤ s.grid.k, ∀ {y : ℝ}
      (hy : y ∈ s.grid.arc l), y ∈ Set.Ico (-A/100) (-β*A) →
      h.DuoProbe hl hy (0,e,0) N σ c F) ∧
  ∀ l ∈ Set.Ico (s.grid.firstFace (-A/100)) (s.grid.firstFace (-β*A)), ∀ hl : l < s.grid.k,
    h.RawSwitch hl (0,e,0) σ a₀ 0

/-- It is enough to control the common two-copy measurements within each
macro interval. The endpoint charge comes from the same observation on
both sides of the physical insertion, including the last such insertion. -/
theorem terminal_finish (hβ : β ≤ 1/100000000) (hn : 1 ≤ N) (ha : N ≤ A)
    (hs : 0 ≤ σ) (hH : σ ≤ duoScale N σ) (hx : ‖x.2.1‖ ≤ 1)
    (hv : ‖((0,e,0):Input)‖ ≤ Real.exp (7*A)*σ) (hf : |Shot.factor A (r₀) x.2.1 X| ≤ σ)
    (hr : Cubic.Warm.reach N * duoScale N σ ≤ 2*(σ*Real.exp (a₀*A)))
    (hsafe : ∀ l ≤ last, (ν₀).real (h₀.safe l)ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hcheck : TerminalCheck W φ m B A)
    (hstrip : b.TerminalStrip X (0,e,0) N σ c F) :
    TerminalGoal h₀ e N σ c F a₀ := by
  let a := Shot.factor A (r₀) x.2.1 X
  have he (k : ℕ) (hk : k < endIndex) (l : ℕ)
      (hl : l ∈ Set.Icc (indices k) (indices (k+1))) (hl' : l ≤ s.grid.k)
      {t : ℝ} (ht : t ∈ s.grid.arc l) (ht' : t ∈ Set.Icc (rtime k) (rtime (k+1)))
      (hy : t ∈ Set.Ico (-A/100) (-β*A)) :
      DirectionWindows W (h₀.adjustedForm ((b.terminalMotion k X).response l) a
        hl' ht (0,e,0)) N (η₁) c F (radiusTime t) (duoScale N σ) (Cubic.Warm.reach N) := by
    have hu : indices (k+1) ≤ last := by
      have hh := b.terminal_levels (show k+1 ≤ endIndex from hk)
      change indices (k+1) ≤ s.grid.firstFace (rtime endIndex) at hh
      rw [b.grid.last] at hh
      exact hh
    refine hcheck b (k:=k) (X:=X) hn ha (hs.trans hH) hx
      (hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le))
      (hf.trans hH) hl' ht hy.2.le (hsafe l (hl.2.trans hu)) ?_
    exact hstrip _ hk _ hl hl' ht ht' hy
  constructor
  · intro l hl hl' t ht hy
    obtain ⟨k,hk,h₁,h₂⟩ := b.terminal_cover hl ht hy
    exact ⟨_,_,_,_,b.terminalMotion k X,a,he k hk l h₁ hl' ht h₂ hy⟩
  intro l hl hl'
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := b.terminal_cell hβ hl
  have h₄ : s.grid.logPoint (l+1) ∈ Set.Icc (rtime k) (rtime (k+1)) := ⟨h₂.1,h₂.2.le⟩
  have hprev : l ∈ Set.Icc (indices k) (indices (k+1)) := ⟨h₁.1,h₁.2.le⟩
  have hsucc : l+1 ∈ Set.Icc (indices k) (indices (k+1)) :=
    ⟨h₁.1.trans (Nat.le_succ _),h₁.2⟩
  have hprice : Cubic.Warm.reach N*duoScale N σ/radiusTime (s.grid.logPoint (l+1))^3/2 ≤
      σ*Real.exp (a₀*A)/radiusTime (s.grid.logPoint (l+1))^3 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,mul_comm _ (2:ℝ)]
    exact div_le_div_of_nonneg_right hr (pow_nonneg (Alarm.Mass.pos _).le _)
  exact ⟨_,_,_,_,b.terminalMotion k X,a,b.terminalMotion_off X h₁.1,
    by simpa only [zero_mul,Real.exp_zero,one_mul] using hf,
    fun p => ((he k hk l hprev hl'.le (s.grid.arc_right l) h₄ h₃ p).entry.capped.mono hprice),
    fun p => ((he k hk (l+1) hsucc hl' (s.grid.arc_left _) h₄ h₃ p).entry.capped.mono hprice)⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
