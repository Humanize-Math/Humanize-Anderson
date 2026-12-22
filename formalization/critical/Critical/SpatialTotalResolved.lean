import Critical.SpatialFourthResolvedSensors
import Critical.SpatialFourthLedgerAt
import Critical.SpatialTotalPanels

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalResolvedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialTotalResolvedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialTotalResolvedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {γ θ : ℝ}

theorem measured_both (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ) (hθ : 0 ≤ θ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → historyExponent m + 22 ≤ θ →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth} {J γ : ℝ} {rates : Contact.Rates}, 0 < γ → ∀ t : ℕ,
        Spatial.Deep.ScarceAt ζ₀ W φ m 2 B J (rates.height φ β J) →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
          (v : Gauge W φ m B (-w.1)) {k : ℕ} (_hk : k ≤ s.grid.k), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) →
          (∀ j < k, ObservedRecord W φ q m 2 B J rates (v.lockedSample w.2.1) j) →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(6*ζ₀.val)*A) ∧
            ∀ (hp : RateProbes s K) {q₀ : ℝ}, 1 ≤ q₀ →
            ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → h.frozenGood k z → h.ActivePrefix z k t q₀ (Real.exp (-γ*A)) →
              h.SensorBound π k (Real.exp (γ*A)) z hp ∧ h.EnergyBound π k (Real.exp (γ*A)) z := by
  obtain ⟨L,hL⟩ := total_panels W φ q B hb K hθ
  refine ⟨L,?_⟩
  intro m hm ht hp hf ζ₀ J γ rates hg t hc
  filter_upwards [hL hm hp hf (saving_pos hg t) hc,
    sensors (W:=W) (B:=B) φ m K hg ht t,
    ledger_at (W:=W) (B:=B) φ m K hg ht t] with A ha hu hl' s w h v k hk hl he hw hr
  obtain ⟨E,hE,hp',ha'⟩ := ha h v hk hl he hw hr
  refine ⟨E,hE,hp',?_⟩
  intro hh q₀ hq H _ _ π hπ
  filter_upwards [hu h hl hk hh hq π hπ,hl' h hl hk hh hq π hπ] with z hz hz'
  exact fun hn hs hi => ⟨hz hs hi (ha' z hn),hz' hs hi (ha' z hn)⟩


open Alarm.OffBall
theorem resolved_both (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) {b : ℝ} (hb' : 0 < b)
    (K : ℝ) (hθ : 0 ≤ θ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → historyExponent m + 22 ≤ θ →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m → m.Profiles →
      ∀ {ζ₀ : Spatial.Deep.Depth} {J η κ ℋ : ℝ} {rates : Contact.Rates}, 0 < η → 0 < κ → 6*ζ₀.val+10 ≤ ℋ →
        Spatial.Deep.ScarceAt ζ₀ W φ m 2 B J (rates.height φ β J) →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
          (v : Gauge W φ m B (-w.1)) {k : ℕ}, k ≤ s.grid.k → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
          LockedTests W φ (v.lockedSample w.2.1) k κ ℋ →
          (∀ j < k, ObservedRecord W φ q m 2 B J rates (v.lockedSample w.2.1) j) →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
            ∀ (hp : RateProbes s K) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → h.frozenGood k z → h.SensorBound π k (Real.exp (η*A)) z hp ∧
              h.EnergyBound π k (Real.exp (η*A)) z := by
  obtain ⟨L,hL⟩ := measured_both W φ q B hb' K hθ
  refine ⟨L,?_⟩
  intro m hm ht hp hf prof ζ₀ J η κ ℋ rates hη hκ hℋ hc
  obtain ⟨n,γ₀,hγ₀,ha⟩ := early_activity (J:=J) W φ m prof hb hκ
    (by have := Spatial.Deep.depth_pos ζ₀; positivity : (0:ℝ) ≤ 6*ζ₀.val) hℋ
  let γ := min η γ₀
  have hg : 0 < γ := lt_min hη hγ₀
  filter_upwards [hL hm ht hp hf hg n hc,ha hg (min_le_right _ _),
    eventually_ge_atTop (2:ℝ)] with A h₁ h₂ h₃
  intro s w h v k hk hl he hw hx hy hr
  obtain ⟨E,hE,hp',ha'⟩ := h₁ h v hk hl he hw hr
  obtain ⟨F,hF,hv,hz⟩ := h₂ h v hk hl he hw hx hy
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans ((add_le_add hp' hv).trans ?_),?_⟩
  · have hh : 1+2 ≤ Real.exp (ζ₀.val*A) := by
      linarith only [h₃,Real.add_one_le_exp (ζ₀.val*A),mul_le_mul_of_nonneg_right ζ₀.property s.pos.le]
    rw [← one_add_mul]
    exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  intro hpp H _ _ π hπ
  have hq : 1 ≤ Real.exp (γ*(-w.1))^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg hg.le h.pos.le))
  filter_upwards [ha' hpp hq π hπ] with z hu
  intro han hs
  have hk' := hu (fun he => han (.inl he)) hs (hz z (fun he => han (.inr he)))
  have hu' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left η γ₀) s.pos.le)
  refine ⟨fun j hj hj' x => (hk'.1 j hj hj' x).trans hu',?_⟩
  intro d hd
  obtain ⟨h₁,h₂,h₃⟩ := hk'.2 d hd
  exact ⟨h₁,fun i hi => (h₂ i hi).trans (mul_le_mul_of_nonneg_right hu' (s.grid.pos _).le),h₃⟩


end Room
end Gauge
end Critical.Shield.Method.Vary

