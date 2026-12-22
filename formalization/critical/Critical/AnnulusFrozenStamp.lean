import Critical.AnnulusFrozenSandwich

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenStampFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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
namespace Room
open Shot Shot.Backheat Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {i l n f o a b : ℕ} {u σ H η : ℝ} {μ : Measure (ℕ → Ω)}
  {h : s.Room w} {E : Set (ℕ → Ω)} {T : (ℕ → Ω) → Op}
local notation "touching" => fun x => h.frozen_touch l x \ E
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)


namespace RawMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I)

theorem frozen_stamped {k : ℕ} (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hi : i < s.grid.k) (hk : i ≤ k)
    (hp : frozenAhead s i l a b u H σ ((ν₀).restrict (h.frozenSafe k)) E
      (fun z => sandwich (h.frozenFace hi) z v.2.1 (h.frozenJet v s.surface i z + d.frozen i z))) :
    h.frozenStamped hi l a b u H σ ((ν₀).restrict (h.frozenSafe k)) E v
      (fun z r => h.frozenJet v s.surface r z + d.frozen r z) := by
  have hm := d.frozen_sandwich_meas hw v hi hk
  refine ⟨_,hm.stronglyMeasurable_mk,hm.ae_eq_mk,?_⟩
  intro y
  obtain ⟨F,hF,hc,hp⟩ := hp y
  refine ⟨F,hF,hc,?_⟩
  filter_upwards [hm.ae_eq_mk,hp] with z hz hz'
  intro hx
  unfold frozenEntry
  rw [← hz]
  exact hz' hx

end RawMotion

end Room
end Gauge
end Critical.Shield.Method.Vary
