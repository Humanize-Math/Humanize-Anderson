import PaperAlignment.PowerLensOpeningLow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulOpeningReady : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000
set_option Elab.async false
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
open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}
namespace Board
open Alarm.OffBall Alarm.Selection FlatBoard Tangent.Match


variable [HeatRatio]
open Shot Rings

theorem opening_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hu : β ≤ 1/100000000)
    {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup) {K u : ℝ}
      (g : SensorSetup W φ m B K u), RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ (θ M : ℝ) (t v o : ℕ),
    ∀ᶠ A in atTop, ∀ {N C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) → ‖x.2.1‖ ≤ 1 →
      ∀ {j : ℕ} (_hj : j < Tangent.Radii.count N A θ) {y : ℝ} (e : s.Shot y),
      Tangent.Radii.radius N A θ j ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (j+1) →
      Real.exp y ≤ (⌊A⌋₊:ℝ)^t * Tangent.Radii.radius N A θ 0 →
      ∀ {X : Column} {H : ℝ},
      TrialBudget s (-A,x,0) (Tangent.Radii.radius N A θ 0) X (A^6*H) →
      d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H) →
      0 ≤ d.mildFullMajor hσ X H j → H ≤ Real.exp A*d.mildFullMajor hσ X H j →
      Real.exp (-2*A) ≤ (A^v)⁻¹ →
      d.CurrentSuppressed hσ X H j e (1+1) v o := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [gate_small_ready W φ hβ hu 512,eventually_gt_atTop (0:ℝ)] with B hgate hb
  intro q m K u g hcov hsc family hh hδ hgauge
  have hguard := terminal_safe (restartPrice_nonneg m K) family hh hb hδ hu hT hcov.1 hcov.2
  have htend : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [g.opening_screens hsc hb family hT hh hδ hu hgauge,
    htend.eventually (hgate m family hh hδ),htend.eventually hguard] with R hs hgate hguard
  filter_upwards [hs,htend.eventually hgate,htend.eventually hguard] with J hs hgate hguard
  intro θ M t v o
  obtain ⟨b,hb₀⟩ := opening_supply W φ m hb family.profiles (t*2+4) θ
  obtain ⟨a⟩ := short_initial_lenses q hσ uσ
  let d₀ := openingPower (t*2+4) b+t
  filter_upwards [hs,hguard,hgate (low_order d₀ (v+o)),hb₀ M,
    Cloud.eventual_half (by norm_num : (0:ℝ)<1) (↑(d₀+(v+o)):ℝ),
    eventually_ge_atTop (2304:ℝ),eventually_ge_atTop (1+|a.C|+q.setup.potential),
    eventually_ge_atTop (200*Real.pi),eventually_ge_atTop (8*(2+1+B+1)*Real.exp 2)]
      with A hs hguard hgate hb₀ hcost hA ha hπ hB N C x s d hreg hx hrun hg j hj y e hl hu' hstart X H hX
        hcrude hQ hhQ hv
  obtain ⟨hs,hcal⟩ := hs d hx hrun
  obtain ⟨hy,hi,_⟩ := d.earlier_shot_horizon e hu hj hl hu'
  obtain ⟨hj₀,hS,ht⟩ := d.short_window hj hB hl hu' hstart
  have hf : -β*A = s.grid.logPoint s.grid.k := (final_radius (s.sample 0)).symm
  have hface := (s.grid.first_spec
    (((s.grid.logPoint_mono (Nat.zero_le _)).trans e.arc.1).trans hy) hf.le).2.2
  have hp := (d.earlier_board_strength hx).1
  rw [neg_one_mul,Real.rpow_neg s.pos.le,Real.rpow_natCast] at hcost
  refine d.opening_low e hσ uσ a (b:=b) hj hy hA ha hπ hl hu' hstart hS hX ?_
    hcrude (hguard d.room.self_of_nhds hx hrun _ (s.grid.first_le (hy.trans hface)))
    hQ hhQ hv (hgate d hx hrun) hcost
  intro k hk
  exact hb₀ d hp hj (d.shot_between hj hl hu').2.1 hj₀ ht hs
    (fun _ _ h => hcal h) hreg hg hk hX


end Board
end Gauge
end Critical.Shield.Method.Vary
end
