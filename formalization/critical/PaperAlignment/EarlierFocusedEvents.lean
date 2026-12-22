import PaperAlignment.EarlierFocusedSelect
import PaperAlignment.EarlierJointAll
import PaperAlignment.EarlierRatePhysical

/-! The exception is independent of the tested radius, center, and direction. -/
/-! A common empty band and at most twice the single-sample number of
actual probe levels for the two trajectories. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedEventsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3000000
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

open Alarm.OffBall Alarm.Selection Shot

theorem earlier_focused_events (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∃ D₀ L κ γ α : ℝ, 16 ≤ D₀ ∧ 0 < L ∧ 0 < κ ∧ 0 < γ ∧ 0 < α ∧
      ∀ R J : ℝ, 0 < R → ∃ n : ℕ, ∀ θ M Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n) + 2
      ∀ᶠ N in atTop, ∀ {A C : ℝ} {x : State} {s : Gauge W φ m B A}
        (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
        Through (s.sample x) P (-β*A) (2*R) →
        ∃ D : Set (ℕ → Ω), MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
        ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
        ∀ (e : s.Shot y) (X : TangentV) (b : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U →
        ∀ᵐ p ∂twins W (testing U b), p.1 ∈ d.good → p.2 ∈ d.good →
          p.1 ∉ D → p.2 ∉ D →
          p.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
          p.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
          d.EarlierFocusSelected hk X e Z n b p.1 p.2 U L κ γ
            (Real.exp (-(α*(U/2/Real.exp y)))) := by
  filter_upwards [sample_history W φ hβ hH] with B he
  intro q m hm hh hδ
  obtain ⟨D,J₀,L,κ,γ,α,hD,hJ,hL,hκ,hγ,hα,hf⟩ := earlier_focused_physical W φ m B hm
  let D₀ := max D (8*(φ.radius+m.d.φ.radius))
  refine ⟨D₀,L,κ,γ,α,hD.trans (le_max_left _ _),hL,hκ,hγ,hα,?_⟩
  intro R J hR
  obtain ⟨n,hc⟩ := he q m hm hh hδ (11*R) (2*J)
  refine ⟨n,?_⟩
  intro θ M Z _ f
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((hc (historyDepth θ (chosenPower Z) (2*n))).and hf)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (10:ℝ),
    eventually_ge_atTop (1/J₀),point_changes W φ m B,earlier_physical_probe_states W φ m B]
    with N hn hn' hj hchanges hstates A C x s d hr hx hrun
  obtain ⟨ht,hg⟩ := hT A (hn.trans d.fit.low)
  obtain ⟨D',hD',hp,hq⟩ := ht d.room.self_of_nhds (neg_neg A) hx (earlier_board_cap hR hrun)
  refine ⟨D',hD',hp,?_⟩
  intro k hk y hl hu hs e X b U hU
  have he := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hw := (d.earlier_board_strength hx).1
  have ht₀ := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have heq : Real.sqrt ((Real.exp y)^2) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have h₀₁ := ((d.fit.site_le hr (Nat.zero_le k) hk.le).trans hl).trans_eq heq.symm
  have h₁ := d.tiny_padding hw he le_rfl h₀₁ ht₀
  rw [heq] at h₁
  have h₂ : D*Real.exp y ≤ U :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos y).le).trans hU
  have h₃ : 3*(U/4) + m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U := by
    linarith only [h₁,hU,mul_le_mul_of_nonneg_right
      (show 8*(φ.radius+m.d.φ.radius) ≤ D₀ from le_max_right _ _) (Real.exp_pos y).le]
  have hA := hn'.trans d.fit.low
  have hJ' := (div_le_iff₀' hJ).mp ((hj.trans d.fit.low).trans (scale_floor hA).2)
  have hwa : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  exact d.earlier_focus_selected e hk hr hA hl hu hs hJ' hq
    (hchanges d hk hr hwa hl hu e X) (hstates d hk hr hwa hl hu e X)
    (hg d.room.self_of_nhds he e.arc h₂ h₃)

#print axioms earlier_focused_events
end Board
end Gauge
end Critical.Shield.Method.Vary