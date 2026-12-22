import PaperAlignment.PowerLensCrudeExact
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensCrudeRate : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

theorem crude_exact_rates (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hh : 103 < m.H) :
    ∃ γ > (0:ℝ), ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A →
      0 < w.2.1.2.1 → w.2.1.2.1^2 * N ≤ 64 →
      ∀ {a b : ℝ}, |a| ≤ A → |b| ≤ A → ∀ x : TangentV,
        let X := Tangent.Match.trial a b w.2.1.2.1 x
        let H := trialInput w.2.1.2.1 ⌊A⌋₊ x
        d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H) ∧
        d.AllCellOrders X 128 (Real.exp ((historyExponent m+62)*A)*H) ∧ d.ShortTailOrders hσ X 128 H γ (historyExponent m+62) := by
  obtain ⟨γ,hγ,c,hc,he⟩ := T_crude_short_physical hσ uσ W φ m B family
    (by norm_num : (0:ℝ) < 128)
  refine ⟨γ/2,by positivity,?_⟩
  intro M₀
  filter_upwards [crude_exact_rows hσ uσ W φ m B hh,he M₀,eventually_ge_atTop (c/γ)] with N hm ht hn
  intro A θ M C J s w d hM g hw hg hq a₁ b₁ ha' hb' x X H
  obtain ⟨hp,hcell⟩ := hm d g hw hg hq ha' hb' x
  have htail : d.ShortTailOrders hσ X 128 H γ c := (ht d hM g hw hg hq ha' hb' x).2.2
  refine ⟨hp,hcell,?_⟩
  intro k hk j hj t h hy hi z u hu
  obtain ⟨hsep,Y,hY,hl⟩ := htail hk hj h hy hi z u hu
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((hp hk hj h).1.1) (Real.exp_pos _)
  have hc' : c ≤ A*γ := (div_le_iff₀ hγ).mp (hn.trans d.fit.low)
  have he' : Real.exp (c*A-γ*u)*H ≤ Real.exp ((historyExponent m+62)*A-γ/2*u)*H := by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hH
    have hu' := mul_le_mul_of_nonneg_left hu hγ.le
    have hv := mul_le_mul_of_nonneg_right hc' s.pos.le
    have hc₀ := mul_nonneg hc.le s.pos.le
    have hx := mul_nonneg (historyExponent_nonneg m) s.pos.le
    linarith only [hu',hv,hc₀,hx,s.pos]
  exact ⟨fun h => lens_bound_mono (hsep h) he',Y,hY,lens_bound_mono hl he'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
