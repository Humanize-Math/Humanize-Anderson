import PaperAlignment.EarlierBriefReplica
import PaperAlignment.PowerLensUniformLinear
import PaperAlignment.EarlierBriefSlot
/-! Raw noise localization of a tangent entry at a short positive heat ratio. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefLocalizedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 940000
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

local instance briefLocalizedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance briefLocalizedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)





open Shot
local notation "PT" => UnitTorus × UnitTorus

set_option Elab.async false
variable {τ : ℝ} (hτ : 0 < τ) {p : ℕ} {t : ℝ}
theorem brief_localized_row (h : Regime C N θ) (hk : k ≤ endIndex) (X : TangentV)
    (hw : w ∈ Plate β J A) (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    {S : ℝ} (hs : (Real.exp t)^2 ≤ S) (ht' : rad k ≤ Real.sqrt S)
    (hr : Cubic.Warm.zone N (nearThreshold m φ M) θ S ≤ R)
    (hL : (20*m.dependency)*A*Real.exp t ≤ R) (x : PT)
    {ρ E L : ℝ} (hh : BriefSlot ((h₀).contact hl.le ht) hτ ρ L E)
    (hd : dist x.1 x.2 ≤ 32769*ρ) (hd' : ρ + dist x.1 x.2 ≤ R/5)
    (hH : 0 < H) (hi : d.Higher X p H c) (hp : p ≠ 0) :
    ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (testing R x.1)).space] Y ∧
      Bound ((ν₀).restrict ((h₀).safe l)) p (fun z => d.shortRowEntry hτ hk X hl.le ht x z - Y z)
        (2*(4096*L^11*Real.sqrt E*(4*(Real.exp (c*A)*H)))) := by
  let V := forward (r₀) w.2.1.2.1 X
  let D := Real.exp (c*A)*H
  let G := 4096*L^11*Real.sqrt E
  have hn : 0 < D := mul_pos (Real.exp_pos _) hH
  have hL' := hh.large
  have hG : 0 ≤ G := by unfold G; positivity
  have hv : ‖kinetic V.2.1‖ ≤ D := (norm_snd_le V.2.1.2).trans
    ((norm_snd_le V.2.1).trans ((norm_fst_le V.2).trans ((norm_snd_le V).trans hi.1)))
  have hb : Bound ν₀ p (fun _ => D) D := Bound.constant (Real.norm_of_nonneg hn.le).le
  have hu : Capped ν₀ p (d.driver hk X l) (D+D) :=
    (hi.2.1 l hl.le).sub (hi.2.2 hk l hl.le) hp
  obtain ⟨U,hU,hu⟩ := hu
  let Z := fun z => G • (D+U z)
  have hz : Bound ν₀ p Z (G*(4*D)) := by
    refine ((hb.add hU hp).scale G).mono ?_
    rw [Real.norm_of_nonneg hG]
    exact mul_le_mul_of_nonneg_left (by linarith only [hn]) hG
  let hm := (OffBall.rawInfo W (testing R x.1)).le
  have hx : AEStronglyMeasurable (d.shortRowEntry hτ hk X hl.le ht x) ((ν₀).restrict ((h₀).safe l)) :=
    (d.shortRow_measured hτ hk X hl.le ht x).mono_measure Measure.restrict_le_self
  have hrep := d.brief_replica hτ h h.power hk X hw hl ht hs ht' hr hL x hh hd hd' hn
  have hpair : ∀ᵐ z ∂Twin.law ν₀ hm, z.1 ∈ (h₀).safe l → z.2 ∈ (h₀).safe l →
      ‖d.shortRowEntry hτ hk X hl.le ht x z.1 - d.shortRowEntry hτ hk X hl.le ht x z.2‖ ≤ Z z.1 + Z z.2 := by
    filter_upwards [hrep,(Twin.first ν₀ hm).quasiMeasurePreserving.ae hu,
      (Twin.second ν₀ hm).quasiMeasurePreserving.ae hu] with z h' h₁ h₂ hs₁ hs₂
    refine (h' hs₁ hs₂).trans ?_
    change G*((D+‖kinetic V.2.1‖) + _) ≤ G*(D+U z.1) + G*(D+U z.2)
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,hv]) hG
  obtain ⟨Y,hY,hy⟩ := Twin.complex_interval ((h₀).safe_meas hl.le) hx hz.measured hpair
  refine ⟨Y,hY,?_⟩
  have hmy := (hY.mono hm le_rfl).aestronglyMeasurable (μ:=(ν₀).restrict ((h₀).safe l))
  refine (hz.mono_measure Measure.restrict_le_self).weighted (by norm_num : (0:ℝ) ≤ 2)
    (hx.sub hmy) ?_
  filter_upwards [(ae_restrict_iff' ((h₀).safe_meas hl.le)).mpr hy] with z h'
  exact h'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))




end Board
end Gauge
end Critical.Shield.Method.Vary
end