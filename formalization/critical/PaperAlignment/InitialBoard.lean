import Critical.TransitMomentRates
import PaperAlignment.InitialCubic
import PaperAlignment.InitialFourth

/-! Initial three cost functions on the actual board. One fixed constant Λ
is enough for all ε, all points and all sufficiently large N. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance initBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}

namespace Gauge
open TwoLoop.Return.Difference

open Tangent.Origin
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def BoardInputs (e : Bounds) (g C a b M Λ ε : ℝ) : Prop :=
  Columns (e.D 0) a b g (C*M) C ∧
  Columns (e.F 0) a b g (Λ*g*M/2) (ε/2) ∧
  Columns (e.U 0) a b g (Λ*g^3*M) (Λ*g^3)

def BoardRates (Λ ε : ℝ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ) : Prop :=
  ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} {M : ℝ} (d : Board s w N θ M),
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    let g := w.2.1.2.1
    0 < g →
    (∀ X, d.validThird X 0) ∧
    ∀ a b, |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) g)^2 → |b| ≤ (2+C)*(g^2)^2 →
      BoardInputs (d.price d.cumulant d.fourth) g C a b (g*N^(-1/50:ℝ)) Λ ε

theorem board_rates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hm : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ D : ℝ, 0 < D ∧ ∀ {C : ℝ}, D ≤ C → ∀ᶠ Λ : ℝ in atTop, ∀ ε > 0, ∀ᶠ N in atTop, ∀ {R : ℝ},
      StrongSafe W φ m B J R N → BoardRates Λ ε W φ m B J R N C := by
  obtain ⟨D,hD,hd⟩ := Shot.first_uniform W φ m B J hu
  refine ⟨D,hD,?_⟩
  intro C hc
  have hc' := hD.le.trans hc
  filter_upwards [Shot.third_constant W φ m hm B J hu hc',
    Shot.fourth_decay W φ m B J hu hc'] with Λ hU hF
  intro ε heps
  filter_upwards [hd hc,Shot.rates_initial W φ m hm B J hu,hU,hF,
    grows.eventually (eventually_ge_atTop (2/ε))] with N hf h₂ h₃ h₄ h₅
  intro R hs A θ s w M d hp hy g hg
  obtain ⟨hstart,hfail⟩ := hs s d.room hp hy d.fit
  have hh := h₂ d.room d.fit hp hstart hfail
  refine ⟨d.start_valid hh,?_⟩
  intro a b ha hb
  have he := h₃ d.room d.fit hp hstart hfail a b ha hb
  have hi := h₄ d.room d.fit hp hstart
    (hfail.trans (Real.exp_le_exp.mpr (by linarith only [s.pos] : -100*A ≤ -A)))
  obtain ⟨h₁,h₂',h₃',h₄'⟩ := hi.2 a b ha hb
  have hs₀ : (root N)^(-20:ℤ) ≤ ε/2 := by
    have hu : 1 ≤ root N := Real.one_le_rpow d.fit.positive.le (by norm_num)
    have h₀ := h₅.trans (le_self_pow₀ hu (by decide : (20:ℕ) ≠ 0))
    rw [show (-20:ℤ) = -((20:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast,← one_div,
      div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le hu) 20) (by norm_num)]
    linarith only [(div_le_iff₀ heps).mp h₀]
  refine ⟨?_,⟨hi.1,h₁,h₂'.trans hs₀,h₃'.trans hs₀,fun u =>
    (h₄' u).trans (mul_le_mul_of_nonneg_right hs₀ (norm_nonneg u))⟩,?_⟩
  · rw [d.price_at _ _ (Nat.zero_le _),d.charge_first]
    exact (hf d.room d.fit hp hstart).2 a b ha hb
  have hh : (s.table d.fit d.small d.room 0).Initial ν₀ (Tangent.Radii.radius N A θ 0 ^ 2)
      a b g (Λ*g^3*(g*N^(-1/50:ℝ))) (Λ*g^3) := by
    simp only [table,min_eq_left (Nat.zero_le _)]
    exact he
  exact hh.columns hg (s.table_good d.fit d.small d.room 0)

end Gauge
end Critical.Shield.Method.Vary
