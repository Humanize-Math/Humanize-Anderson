import PaperAlignment.EarlierFocusedJoint

/-! A selected boundary common to the endpoints, all true marked levels,
and both realizations of the trajectory. -/
/-! A common empty band and at most twice the single-sample number of
actual probe levels for the two trajectories. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedSelectInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

variable {x b : UnitTorus} {z z' : ℕ → Ω} {J₀ U κ γ δ : ℝ} {X : TangentV}

variable {Z : ℝ} {D : Set (ℕ → Ω)}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k

def EarlierFocusSelected (hk : k < endIndex) (X : TangentV) (e : s.Shot y)
    (Z : ℝ) (n : ℕ) (b : UnitTorus) (z z' : ℕ → Ω) (U L κ γ δ : ℝ) :=
  ∀ p : PT, ∃ a : Fin (2*(2*n)+1),
    let i := candidate θ (chosenPower Z) k a
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
    Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
    (∀ x ∈ ({p.1,p.2} : Set UnitTorus), dist b x ≤ U/960 →
      d.EarlierActiveList hi X x y z z' n U L κ γ δ) ∧
    ∀ v, v = z ∨ v = z' →
      (∀ x, d.ChangeCells i hi X y n x v) ∧
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
        d.room.self_of_nhds.Vacant v u (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
      d.EarlierProbeState (y:=y) i hi X v ∧
      ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
        Reading.report (d.point e).positive (d.pointRow e hl X v) p =
        d.pointOld e hi X v p - Reading.jump (d.point e) v
          (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
          ∑ j ∈ Finset.Ico i l, Reading.report (d.point e).positive (d.pointMotion e j X v) p

theorem earlier_focus_selected (hk : k < endIndex) (hr : Regime C N θ)
    (hA : 10 ≤ A) (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hs : (n₀)^(largePower θ (chosenPower Z) (2*n)+2)*r₀ ≤ Real.exp y)
    (hJ : 1 ≤ J₀*(n₀)^2)
    (hD : ∀ z ∉ D, Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
      s.grid.k n (historyDepth θ (chosenPower Z) (2*n)))
    (hf : d.ChangesAt e hk X)
    (he : ∀ᵐ z ∂ν₀, z ∈ d.good → z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ (i : ℕ) (hi : i ≤ k), d.EarlierProbeState (y:=y) i (hi.trans hk.le) X z)
    (hw : ∀ᵐ p ∂twins W (testing U b), (h₀).EarlierReturnGates
      (s.grid.firstFace y) b p.1 p.2 U J₀ L κ γ δ) :
    ∀ᵐ p ∂twins W (testing U b), p.1 ∈ d.good → p.2 ∈ d.good →
      p.1 ∉ D → p.2 ∉ D →
      p.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      p.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      d.EarlierFocusSelected hk X e Z n b p.1 p.2 U L κ γ δ := by
  have hc (z) (hz : z ∉ D) : Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
      (ind (k+1)) n (historyDepth θ (chosenPower Z) (2*n)) :=
    fun j hj hj' => hD z hz j (hj.trans (d.restart_level_open hk).le) hj'
  unfold ChangesAt at hf
  have hm := (Alarm.OffBall.rawInfo W (testing U b)).le
  have h₁ := hf.and ((d.point_entries e X).and he)
  filter_upwards [hw,(Twin.first ν₀ hm).quasiMeasurePreserving.ae h₁,
    (Twin.second ν₀ hm).quasiMeasurePreserving.ae h₁] with z hw h₁ h₂ hg hg' hd hd' hs₁ hs₂ p
  obtain ⟨a,hal,hau,_,_,hv⟩ := d.earlier_common_wide hr hk hA hl hu hs p (hc _ hd) (hc _ hd')
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have hx := (d.shot_between hk hl hu).2.2
  have hz := d.point_cells hr hk hl hu (hc _ hd) a X
  have hz' := d.point_cells hr hk hl hu (hc _ hd') a X
  refine ⟨a,hal,hau,?_,?_⟩
  · intro x hx' hb
    exact d.earlier_focus_joint e (hi.trans hk.le) hA hu hJ hx
      (hv _ (.inl rfl) x hx') (hv _ (.inr rfl) x hx') (hz x) (hz' x) hb hw
  intro v hv₀
  refine ⟨?_,hv v hv₀,?_,?_⟩
  · rcases hv₀ with rfl|rfl
    · exact hz
    exact hz'
  · rcases hv₀ with rfl|rfl
    · exact h₁.2.2 hg hs₁ i hi
    exact h₂.2.2 hg' hs₂ i hi
  intro l hil hl'
  rcases hv₀ with rfl|rfl
  · rw [h₁.2.1 _ l hil hl' p,d.point_report e (hi.trans hk.le) X _ p,h₁.1 hg hs₁ i hi p]
  rw [h₂.2.1 _ l hil hl' p,d.point_report e (hi.trans hk.le) X _ p,h₂.1 hg' hs₂ i hi p]

end Board
end Gauge
end Critical.Shield.Method.Vary