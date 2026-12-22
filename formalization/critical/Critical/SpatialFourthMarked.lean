import Critical.SpatialFourthGeometry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthMarkedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialFourthMarkedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthMarkedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot Alarm.OffBall

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {κ Q ℋ : ℝ}

theorem early_activity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (prof : m.Profiles)
    (hb : 0 < B) (hκ : 0 < κ) (hQ : 0 ≤ Q) (hh : Q+10 ≤ ℋ) :
    ∃ (n : ℕ) (γ₀ : ℝ), 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      (v : Gauge W φ m B (-w.1)) {k : ℕ}, k ≤ s.grid.k → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
      s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
      LockedTests W φ (v.lockedSample w.2.1) k κ ℋ →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-Q*A) ∧
        ∀ z ∉ E, h.ActivePrefix z k n (Real.exp (γ*(-w.1))^2) (Real.exp (-γ*A)) := by
  obtain ⟨n,C,γ₀,hC,hγ₀,h₁⟩ := arranged (J:=J) W φ m prof hb hκ hQ hh
  refine ⟨n+1,min γ₀ (β/2),lt_min hγ₀ (half_pos q.beta),?_⟩
  intro γ hγ he
  obtain ⟨he,hg⟩ := le_min_iff.mp he
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h₁ hγ he)
  filter_upwards [eventually_ge_atTop M,sufficient (W:=W) (B:=B) m hγ
    (hg.trans_lt (half_lt_self q.beta)) C n] with A ha hu
  intro s w h v k hk hl hf ht hx hv
  obtain ⟨E,hE,hp,hy⟩ := hM (-w.1) (ha.trans hl) (h.aligned v hf) rfl hx
    (early_times v hl hf hk ht).1 hv
  refine ⟨E,hE,hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hQ))) (by norm_num)),?_⟩
  exact fun z hz => h.aligned_support v hl hf hk ht (hy z hz) hC (hu h hl)

end Room
end Gauge
end Critical.Shield.Method.Vary
