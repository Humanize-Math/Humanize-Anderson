import Critical.SpatialTotalResolved
import Critical.SpatialTotalLocked
import Critical.SpatialTotalKernelGauge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalPrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialTotalPrefixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialTotalPrefixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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
variable {γ θ : ℝ}


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem aligned_endpoint (v : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊) {k : ℕ}
    (hk : k ≤ s.grid.k) (ht : s.grid.logPoint k < -β*(-w.1)) :
    let a := v.lockedSample w.2.1
    k ≤ a.r.k ∧ a.r.logPoint k = s.grid.logPoint k := by
  intro a
  obtain ⟨hb,hv⟩ := early_times v hl he hk ht
  refine ⟨hb,?_⟩
  rw [Mesh.logPoint,Mesh.logPoint,min_eq_left hb,min_eq_left hk,hv _ le_rfl]

theorem stopped_both (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) {b : ℝ} (hb' : 0 < b)
    (K : ℝ) (hθ : 0 ≤ θ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → historyExponent m + 22 ≤ θ →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Clipping W φ (64*ζ₀.val) B →
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
          (v : Gauge W φ m B (-w.1)) {k : ℕ}, k ≤ s.grid.k → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
          AdmissibleRecord W φ q m 2 B J (v.lockedSample w.2.1) →
          Through (s.lockedRolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
            ∀ (hp : RateProbes s K) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → h.frozenGood k z → h.SensorBound π k (Real.exp (η*A)) z hp ∧
              h.EnergyBound π k (Real.exp (η*A)) z := by
  obtain ⟨L,hL⟩ := resolved_both W φ q hb hb' K hθ
  refine ⟨L,?_⟩
  intro m hm ht hp hf ζ₀ hc hT hh hδ hu
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) hf hb hT).and
    (all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  intro η hη
  obtain ⟨e,he,_⟩ := hpeel J
  have hα : 0 ≤ 64*ζ₀.val := by have := Spatial.Deep.depth_pos ζ₀; positivity
  obtain ⟨κ,hκ,hp'⟩ := he.stopped_tests (by norm_num) hb hf hα hc hT hh hK hk' hm'
  have hs := Spatial.Deep.scarcity he (by norm_num) hb hf hc hT hh hK hk' hm'
  have hcost : 6*ζ₀.val+10 ≤ 64*ζ₀.val := by linarith only [ζ₀.property]
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and hp')
  filter_upwards [hL hm ht hp hf hf.profiles hη hκ hcost hs,eventually_ge_atTop M]
    with A ha ha' s w h v k hk hl he hw hx hy hr
  obtain ⟨hi,hp⟩ := hd _ (ha'.trans hl)
  have hlen : (v.lockedSample w.2.1).i.length = -w.1 := record_length v.pos _
  have hh := (s.locked_through v w.2.1 hl he hw).mp hr
  obtain ⟨hk',hv⟩ := aligned_endpoint v hl he hk hw
  obtain ⟨h₁,h₂⟩ := hp hlen hy (hi _ hlen hy) hh hk' hv.le
  exact ha h v hk hl he hw hx h₁ h₂

end Room
end Gauge
end Critical.Shield.Method.Vary

