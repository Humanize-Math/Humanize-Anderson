import Critical.SpatialTotalInstall

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialTotalUniformSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialTotalUniformBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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




/-- The trial cost fixes the required localization before a method is selected. -/
def sensor_exponent (q : Plan β) (h : ℝ) :=
  let L := switch_exists.choose
  let δ := 10*q.setup.δ
  q.setup.M*(2*L*((L/h+L/δ)*(17/δ*(2*h+1+6*δ))))*q.setup.loss.K+22

theorem sensor_exponent_eq (m : Method q.setup) :
    sensor_exponent q m.H = historyExponent m + 22 := rfl

theorem uniform_energy (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) (h₀ : ℝ)
    {b : ℝ} (hb' : 0 < b) (K : ℝ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, m.H = h₀ → L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Clipping W φ (64*ζ₀.val) B →
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
          (_v : Gauge W φ m B (-w.1)) {k : ℕ}, k ≤ s.grid.k → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
          h.AgreesAt k →
          Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
            ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → z ∈ h.frozenSafe k → h.EnergyBound π k (Real.exp (η*A)) z := by
  obtain ⟨L,hL⟩ := actual_both W φ q hb hb' K (le_max_left 0 (sensor_exponent q h₀))
  refine ⟨L,?_⟩
  intro m hh hm hp hf ζ₀ hc hT hh' hδ hu
  subst h₀
  have he := hL hm ((sensor_exponent_eq m).ge.trans (le_max_right _ _)) hp hf hc hT hh' hδ hu
  filter_upwards [he] with R hr
  filter_upwards [hr] with J hJ
  intro η hη
  filter_upwards [hJ hη,Method.meshes hp q.setup] with A ha hm s w h v k hk hl he hw hx hy hr
  have hK : RateProbes s K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb' y _) (hm s.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  obtain ⟨E,hE,hp',ha'⟩ := ha h v hk hl he hw hx hy hr
  refine ⟨E,hE,hp',?_⟩
  intro H _ _ π hπ
  filter_upwards [ha' hK π hπ] with z hz
  exact fun hu hv => (hz hu (h.frozenSafe_good hv)).2

end Room
end Gauge
end Critical.Shield.Method.Vary

