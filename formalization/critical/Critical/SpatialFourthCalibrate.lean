import Critical.SpatialFourthUnits

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthCalibrateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)
local instance spatialFourthCalibrateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthCalibrateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot

def SensorBound (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2) (k : ℕ) (D : ℝ)
    (z : ℕ → Ω) (hp : RateProbes s K) : Prop :=
  ∀ j < k, ∀ hj : j < s.grid.k, ∀ x : UnitTorus,
    ‖(h.frozenLinear hj hp z x).comp (h.frozenNoise π j z)‖ ≤ D

def saving (γ : ℝ) (J : ℕ) := γ/(PlaneCost.degree J : ℝ)

theorem saving_pos {γ : ℝ} (hγ : 0 < γ) (J : ℕ) : 0 < saving γ J := by
  unfold saving PlaneCost.degree
  positivity

theorem sensors (φ : UnitTorusMollifier) (m : Method q.setup) (K : ℝ)
    {γ θ : ℝ} (hγ : 0 < γ) (ht : historyExponent m + 22 ≤ θ) (J : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w), A ≤ -w.1 →
      ∀ {k : ℕ} (hk : k ≤ s.grid.k) (hp : RateProbes s K) {q₀ : ℝ}, 1 ≤ q₀ →
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
        (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
      ∀ᵐ z ∂ν₀, h.frozenGood k z → h.ActivePrefix z k J q₀ (Real.exp (-γ*A)) →
        (∀ j, ∀ hj : j < k, h.Panel (hj.trans_le hk) z (-w.1)
          (Real.exp (saving γ J*(-w.1))) (Real.exp (-θ*A))) →
        h.SensorBound π k (Real.exp (γ*A)) z hp := by
  have he : (PlaneCost.degree J : ℝ)*saving γ J ≤ γ := by
    have hh : 0 < (PlaneCost.degree J : ℝ) := by unfold PlaneCost.degree; positivity
    rw [saving,mul_div_cancel₀ _ hh.ne']
  filter_upwards [plane_universal (W:=W) (B:=B) φ m,
    PlaneCost.limits (W:=W) (B:=B) φ m K (saving_pos hγ J) ht] with A hc ha
  intro s w h hA k hk hp q₀ hq H _ _ π hπ
  obtain ⟨hl,hu⟩ := (ha h k hk).fee_le J he
  have hh := (hc h hA π hπ K hp).terminal hk hq (Real.exp_pos _).le (Real.exp_pos _).le hl
    (M:=-w.1) (F:=Real.exp (-θ*A))
  filter_upwards [hh] with z hz hs hi hg j hj _ x
  exact (hz hs hi hg j hj x).trans hu

end Room
end Gauge
end Critical.Shield.Method.Vary
