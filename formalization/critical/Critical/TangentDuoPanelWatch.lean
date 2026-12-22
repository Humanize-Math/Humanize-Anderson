import Critical.TangentDuoPanelTickets
import Critical.SpatialTotalGiven
import Critical.SpatialTotalCosts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPanelWatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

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
local instance duoPanelWatchSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoPanelWatchBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small



open Shot Alarm.OffBall

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {γ θ : ℝ}




theorem panel_sensors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) (h₀ : ℝ)
    {b : ℝ} (hb' : 0 < b) (K : ℝ) :
    let L := (4*(max 0 (sensor_exponent q h₀)+56)+4)/
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb' K).choose_spec.choose
    ∀ {m : Method q.setup}, m.H = h₀ → L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Clipping W φ (64*ζ₀.val) B → 
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0))
          {k : ℕ}, k ≤ s.grid.k → Trajectory.Body.Safe β J A x → s.grid.logPoint k < -β*A →
          h.AgreesAt k → Through (s.sample x) P (-β*A) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
            ∃ hp : RateProbes s K,
            ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → z ∈ h.frozenSafe k → h.SensorBound π k (Real.exp (η*A)) z hp := by
  intro L m hh hm hp hf ζ₀ hc hT hh' hδ hu
  subst h₀
  filter_upwards [given_interior W φ q hb hb' K (le_max_left 0 (sensor_exponent q m.H)) hm hp hf hc hT hh' hδ hu] with R hr
  filter_upwards [hr] with J hJ
  intro η hη
  obtain ⟨n,γ,_,hγ,hη',he⟩ := hJ hη
  let θ := max 0 (sensor_exponent q m.H)
  have hc' : historyExponent m + 22 ≤ θ := (sensor_exponent_eq m).ge.trans (le_max_right _ _)
  filter_upwards [he,Method.meshes hp q.setup,prefix_costs (W:=W) (B:=B) φ m K hγ hη' hc' n]
    with A ha hmesh hc₀ s x h k hk hx hy hy' hf'
  have hu := (ha h).2
  simp only [neg_neg] at hu
  have ht : Through (s.rolling A x) P (s.grid.logPoint k) R := by
    apply (s.through s x le_rfl rfl hy).mpr
    exact fun i hi t ht₀ ht₁ => hf' i hi t ht₀ (ht₁.trans hy.le)
  obtain ⟨E,hE,hp',ha'⟩ := hu s hk le_rfl trivial hy hx hy' ht
  have hK : RateProbes s K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb' y _)
      (hmesh s.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  refine ⟨E,hE,hp',hK,?_⟩
  intro H _ _ π hπ
  filter_upwards [hc₀ h (by change A ≤ - -A; rw [neg_neg]) hk hK π hπ] with z hz
  exact fun hv hx => (hz (h.frozenSafe_good hx) (ha' z hv)).1

end Room

namespace FlatBoard

variable {θ D₀ : ℝ} {h : s.Room w} (b : FlatBoard h θ D₀)
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)

theorem panel_interior {j i : ℕ} (hi : i ∈ b.faces j) :
    s.grid.logPoint ((level) (j+1)) < -β*A := by
  have hp := (Finset.mem_Ico.mp hi).2
  have hl : 0 < (level) (j+1) := (Nat.zero_le _).trans_lt hp
  by_contra! hle
  have ht := (b.grid.interval (j+1)).2.trans hle
  have hs : b.grid.atTime (j+1) ≤ s.grid.logPoint ((level) (j+1)-1+1) := by
    rwa [Nat.sub_add_cancel hl]
  exact (not_lt.mpr (s.grid.first_le hs)) (Nat.sub_lt hl Nat.zero_lt_one)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

