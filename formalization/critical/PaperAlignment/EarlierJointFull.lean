import PaperAlignment.EarlierJointWindow
import PaperAlignment.EarlierJointCompare

/-! One physical expansion for all radii. The short and separated cases use the same event, motion constants and truncation levels. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}



theorem earlier_physical_expansion (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H₀ : ℝ} (hH₀ : 0 ≤ H₀) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup) {K u : ℝ},
    SensorSetup W φ m B K u → Screens W φ m 2 B (crudePrice m+13) →
    Alarm.Family m → TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β →
    (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ K₀ : ℝ, 0 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n r : ℕ, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
    ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ κ ∧
      ∀ K₂ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n) + 2
      ∃ g : TrueRule q, ∀ a : ℕ, 0 < a → ∀ᶠ N in atTop,
        4*(16*|M|+2) ≤ N^(θ/2) ∧
        ∀ {A C : ℝ} {x : State} {s : Gauge W φ m B A}
        (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
        Through (s.sample x) P (-β*A) (2*R) →
        ∃ (D : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ), MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H₀*A) ∧
        Bound ν₀ a Y (bareCost q A (f*2+4) ((f*2+4)*r)) ∧
        ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∃ e : s.Shot y,
          let cut := (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0
          d.NearWindow e k f κ η K₀ ∧
          (Real.exp y ≤ cut → d.BareObservation e D n Y) ∧
          (cut ≤ Real.exp y → ∀ X : TangentV, ∃ t : d.TrueTable hk e X Z n g K₂, ∃ E : (ℕ → Ω) → ℝ,
            Bound ν₀ 256 E (Real.exp (-K₂*A)) ∧ SimultaneousPoint D t E ∧
            ∀ (b : UnitTorus) {U : ℝ}, earlierSpan m φ M*A*Real.exp y ≤ U →
              JointCompare D t E b U) := by
  filter_upwards [earlier_simultaneous W φ hβ hH₀,eventually_gt_atTop (0:ℝ)]
    with B he hB
  intro q m K u hs hsc hFam hT hh hδ hg K₀ hK hK'
  filter_upwards [SensorSetup.earlier_supp_motions hs hsc hB hFam hT hh hδ hβ hg hK hK',
    eventually_gt_atTop (0:ℝ)] with R hm hR
  filter_upwards [hm] with J hm
  obtain ⟨n,r,hb⟩ := he q m hFam hh hδ (11*R) (2*J)
  refine ⟨n,r,?_⟩
  intro θ hθ M
  obtain ⟨κ,η,hκ,hη,hη',h⟩ := hm hθ M
  refine ⟨κ,η,hκ,hη,hη',?_⟩
  intro K₂ Z hZ f
  obtain ⟨g,hg⟩ := hb M K₂ θ Z hZ
  refine ⟨g,?_⟩
  intro a ha
  filter_upwards [h,hg a ha,earlier_insertion_events W φ m B,eventually_ge_atTop (10:ℝ)]
    with N hc ht hn hN
  refine ⟨hc.1,?_⟩
  intro A C x s d hr hx hrun
  obtain ⟨hw,h₁,h₂⟩ := d.earlier_board_strength hx
  obtain ⟨D,Y,hD,hp,hY,hy⟩ := ht d hr (neg_neg A) hx (earlier_board_cap hR hrun)
  refine ⟨D,Y,hD,hp,hY,?_⟩
  intro k hk y hl hu
  obtain ⟨e,hs₀,hs₁⟩ := hy hk y hl hu
  obtain ⟨h₃,h₄,h₅⟩ := d.earlier_shot_horizon e hβ hk hl hu
  have hh : d.NearWindow e k f κ η K₀ := d.earlier_near_window e hr hk hl
    (by linarith only [hN]) (hc.2 d hr hw h₁ h₂ hrun e h₃ h₄)
  refine ⟨e,hh,hs₀,?_⟩
  intro hs X
  obtain ⟨t,E,hE,hE'⟩ := hs₁ hs X
  refine ⟨t,E,hE,hE',?_⟩
  intro b U hU
  have h₆ : 0 ≤ earlierSpan m φ M :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) m.dependency_pos.le).trans (le_max_left _ _)
  have := s.pos
  exact joint_compare t E hr (hN.trans d.fit.low) hZ hl hu hE' b ((show 0 ≤ earlierSpan m φ M*A*Real.exp y by positivity).trans hU)
    (hn d hr hw e h₅ X b hU)

#print axioms earlier_physical_expansion
end Board
end Gauge
end Critical.Shield.Method.Vary