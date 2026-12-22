import Critical.TangentDuoPanelTickets

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelLagFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance routePanelLagSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelLagBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

theorem PanelWide.past (hh : b.PanelWide k X v a H c)
    (hl : l < s.grid.k) (i : ℕ) (μ : Measure (ℕ → Ω)) (hμ : μ ≤ ν₀) :
    FrozenCoarse (P:=P) i l μ (fun z r => b.earlierJet k X v a r z) 1 (Real.exp (c*A)*H) := by
  intro r hr
  obtain ⟨Y,hY,hy⟩ := hh.2 r ((Finset.mem_Icc.mp hr).2.trans hl.le)
  refine ⟨Y, (hY.limit (by decide : (128:ℕ) ≤ 256)).mono (le_of_eq ?_), ?_⟩
  · ring
  filter_upwards [ae_mono hμ hy] with z hz
  simpa only [one_mul] using hz

theorem panel_stamp (hd : CommonDecision h) (hl : l ∈ b.faces j)
    (hi : i < l) (hu : i+1 < s.grid.k) {o : ℕ}
    (hp : frozenAhead s i l r o u₀ H 1 ((ν₀).restrict (h.safe ((level) (j+1)))) E
      (b.earlierMark k X v a (s.full_trial hu))) :
    h.frozenStamped (Nat.lt_of_succ_lt hu) l r o u₀ H 1 ((ν₀).restrict (h.safe ((level) (j+1)))) E v
      (fun z p => b.earlierJet k X v a p z) := by
  have hm := b.earlier_measured k X v a (s.full_trial hu)
  rw [first_full s hu] at hm
  let T := b.earlierMark k X v a (s.full_trial hu)
  have he : T =ᵐ[((ν₀).restrict (h.safe ((level) (j+1))))] hm.mk T :=
    ae_mono (Measure.restrict_mono (Shot.later_safe h
      (hi.trans (Finset.mem_Ico.mp hl).2).le) le_rfl) hm.ae_eq_mk
  refine ⟨hm.mk T,hm.stronglyMeasurable_mk, ?_, ?_⟩
  · filter_upwards [he] with z hz
    exact (b.earlier_face hu (hd.face i _) k X v a z).trans hz
  intro y
  obtain ⟨F,hF,hc,hp⟩ := hp y
  refine ⟨F,hF,hc,?_⟩
  filter_upwards [he,hp] with z hz h₁ h₂
  rw [frozenEntry,←hz]
  exact h₁ h₂

/-- Only the displacement between the two calibration times is retained. -/
def panelMove (j k l : ℕ) (X : Column) (a : ℝ) (z : Z₀) (x : UnitTorus) :=
  ‖h.frozenVectorRate l z 0 ((a:ℂ) •
    ((b.terminalMotion k X).response l z - (b.terminalMotion (j+1) X).response l z)) x‖

theorem panel_move_eq (j k l : ℕ) (X : Column) (v : Input) (a : ℝ) :
    h.frozenCurrent l 1 (b.earlierJet (j+1) X v a l)
      (fun z i => b.earlierJet k X v a i z) = b.panelMove j k l X a := by
  funext z x
  simp only [frozenCurrent,earlierJet,correctedJet,sub_sub_sub_cancel_left,one_mul,
    panelMove,smul_sub]

def PanelSlices (j : ℕ) (X : Column) (v : Input) (a H : ℝ)
    (r f n : ℕ) (u₀ : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∀ l ∈ b.faces j, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
    ∀ i, i < l → ∀ hi : i+1 < s.grid.k,
      A^f*s.grid.t (i+1) ≤ s.grid.t (l+1) →
      s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t (i+1) →
      let o := Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))
      ∃ k, (k = 0 ∨ (level) k ≤ i) ∧
        frozenAhead s i l r o u₀ H 1 ((ν₀).restrict (h.safe ((level) (j+1)))) E (b.earlierMark k X v a (s.full_trial hi)) ∧
        frozenHistory s l r o u₀ H ((ν₀).restrict (h.safe ((level) (j+1)))) E (b.panelMove j k l X a)

theorem panel_slices (hd : DecisionJets W φ m B) (hd' : CommonDecision h)
    (hh : ∀ k, b.PanelWide k X v a H c)
    (hp : b.PanelSlices j X v a H r f n u₀ E) :
    b.PanelHistory j X v a H r f n u₀ c E := by
  intro l hl ht i hi h₁ h₂
  have hℓ := (Finset.mem_Ico.mp hl).2
  have hL := hℓ.trans_le (s.flat_shot b.grid (j+1)).bound
  have hu : i+1 < s.grid.k := lt_of_le_of_lt (Nat.succ_le_of_lt hi) hL
  obtain ⟨k,hk,hk₁,hk₂⟩ := hp l hl ht i hi hu h₁ h₂
  refine ⟨fun z y => b.earlierJet k X v a y z, ?_,
    PanelWide.past b (hh k) hL i _ Measure.restrict_le_self,
    b.panel_stamp hd' hl hi hu hk₁, ?_⟩
  · exact ae_mono (Measure.restrict_mono (Shot.later_safe h hℓ.le) le_rfl)
      (b.terminal_follows hd (hd'.jet v) X a hL.le hk)
  rw [b.panel_move_eq]
  exact hk₂

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

