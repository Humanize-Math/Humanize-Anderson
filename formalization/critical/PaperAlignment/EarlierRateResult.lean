import PaperAlignment.EarlierRatePhysical
import PaperAlignment.EarlierDriftResult

/-! Physical earlier-boundary expansion, local comparison of the old part and intervening motions, and all derivative gates at once. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierRateResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem earlier_physical_rates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H₀ : ℝ} (hH₀ : 0 ≤ H₀) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup) {K u : ℝ},
    SensorSetup W φ m B K u → Screens W φ m 2 B (crudePrice m+13) →
    Alarm.Family m → TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β →
    (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∃ (L₀ : ℝ) (c : EarlierDrift) (D₀ G L α : ℝ), 2 ≤ L₀ ∧ 4 ≤ D₀ ∧ 1 ≤ G ∧ 1 ≤ L ∧ 0 < α ∧ ∀ K₀ : ℝ, 0 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ a₀ : PulseInitial q, ∃ n r r' : ℕ, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
    ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ κ ∧
      ∀ K₂ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n) + 2
      ∃ g : TrueRule q, ∀ a : ℕ, 0 < a → ∀ᶠ N in atTop,
        4*(16*|M|+2) ≤ N^(θ/2) ∧
        ∀ {A C : ℝ} {x : State} {s : Gauge W φ m B A}
        (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
        Through (s.sample x) P (-β*A) (2*R) →
        ∃ (D E₀ : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ) (F : ℝ),
        MeasurableSet E₀ ∧ (ν₀).real E₀ ≤ 3 * Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
        MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H₀*A) ∧
        Bound ν₀ a Y (bareCost q A (f*2+4) ((f*2+4)*r)) ∧
        ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∃ e : s.Shot y,
          let cut := (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0
          d.RateWindow e E₀ D₀ G L α K F ∧ d.NearWindow e k f κ η K₀ ∧
          (Real.exp y ≤ cut → d.BareObservation e D n Y ∧ d.EarlierStartRows e a₀ k f r' κ η K₀) ∧
          (cut ≤ Real.exp y → ∀ X : TangentV, ∃ t : d.TrueTable hk e X Z n g K₂, ∃ E : (ℕ → Ω) → ℝ,
            Bound ν₀ 256 E (Real.exp (-K₂*A)) ∧ SimultaneousPoint D t E ∧
            (∀ {H : ℝ}, ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H → EarlierRemainder t D κ η K₀ H ∧
              DriftRemainder c t D κ η K₀ L₀ H) ∧
            (∀ (b : UnitTorus) {U : ℝ}, L₀*Real.exp y ≤ U →
              DriftCompare c D t E b (U/2) U) ∧
            ∀ (b : UnitTorus) {U : ℝ}, earlierSpan m φ M*A*Real.exp y ≤ U →
              JointCompare D t E b U) := by
  filter_upwards [earlier_physical_sides W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B he hB
  intro q m K u hs hsc hFam hT hh hδ hg
  obtain ⟨L₀,c,hL₀,hm⟩ := he q m hs hsc hFam hT hh hδ hg
  obtain ⟨D₀,G,L,α,_,hG,hL,hα,hR⟩ := SensorSetup.earlier_rate_physical hs hB hFam hT hh hδ hβ
  refine ⟨L₀,c,max 4 D₀,G,L,α,hL₀,le_max_left _ _,hG,hL,hα,?_⟩
  intro K₀ hK hK'
  filter_upwards [hm K₀ hK hK',hR] with R hm hR
  filter_upwards [hm,hR] with J hm hR
  obtain ⟨a₀,n,r,r',hb⟩ := hm
  refine ⟨a₀,n,r,r',?_⟩
  intro θ hθ M
  obtain ⟨κ,η,hκ,hη,hη',h⟩ := hb hθ M
  refine ⟨κ,η,hκ,hη,hη',?_⟩
  intro K₂ Z hZ f
  obtain ⟨g,hg⟩ := h K₂ Z hZ
  refine ⟨g,?_⟩
  intro a ha
  filter_upwards [hg a ha,hR] with N ht hw
  refine ⟨ht.1,?_⟩
  intro A C x s d hr hx hrun
  obtain ⟨D,Y,hD,hp,hY,hy⟩ := ht.2 d hr hx hrun
  obtain ⟨E,F,hE,hp',he⟩ := hw d hr hx hrun
  refine ⟨D,E,Y,F,hE,hp',hD,hp,hY,?_⟩
  intro k hk y hl hu
  obtain ⟨e,hm,hs₀,hs₁⟩ := hy hk y hl hu
  refine ⟨e,?_,hm,hs₀,hs₁⟩
  intro b U hU
  exact he hk hl hu e b ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans hU)

#print axioms earlier_physical_rates
end Board
end Gauge
end Critical.Shield.Method.Vary