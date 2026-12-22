import Critical.TransitFrozenMotion
import Critical.AnnulusResponseMeas
import Critical.AnnulusFrozenMeas
import Critical.AnnulusFrozenTickets

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenSandwichFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem frozen_green_compact (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) :
    IsCompactOperator (a.G z) := by
  let R := a.G z
  have he : R = a.b.ref.G * (1-(a.b.V z + a.a.L a.s)*R) := by
    ext x : 1
    let f : UnitTorusDomain := ⟨R x,(a.inverse z).inDomain x⟩
    have hh : a.b.A z f + a.a.L a.s (R x) = x := (a.inverse z).apply_inverse x
    rw [a.b.apply,add_assoc] at hh
    change R x = a.b.ref.G (x-(a.b.V z (R x) + a.a.L a.s (R x)))
    rw [← eq_sub_of_add_eq hh]
    exact (a.b.ref.inv.inverse_apply f).symm
  change IsCompactOperator R
  rw [he]
  exact a.b.ref.compact.comp_clm _

namespace RawMotion
open Tangent.Cylindrical Channel
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I)

theorem frozen_right (hl : l ≤ s.grid.k) {R : (ℕ → Ω) → Op}
    (hr : StronglyMeasurable R) (hc : ∀ z, IsCompactOperator (R z)) :
    AEStronglyMeasurable (fun z => d.frozen l z * R z) ν₀ := by
  obtain ⟨V,hV,he⟩ := h.frozen_field_version (coord (j+1)) hl d.measured
  exact (measured_compact hV hr.aestronglyMeasurable (.of_forall hc)).congr
    (he.mono fun z hz => congrArg (· * R z) hz)

theorem frozen_sandwich_meas {k : ℕ} (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hi : i < s.grid.k) (hk : i ≤ k) :
    AEStronglyMeasurable (fun z => sandwich (h.frozenFace hi) z v.2.1
      (h.frozenJet v s.surface i z + d.frozen i z)) ((ν₀).restrict (h.frozenSafe k)) := by
  let a := h.frozenFace hi
  have hb : StronglyMeasurable a.b.V := h.frozenV_meas i
  have hg := green_meas a hb
  have hv := insertion_meas a hb v.2.1
  have hu := d.frozen_right hi.le hg (frozen_green_compact a)
  have ht := (h.frozenJet_meas hw hi.le v).mono_measure (Measure.restrict_mono
    (h.frozen_later hk) le_rfl)
  have he : (fun z => sandwich (h.frozenFace hi) z v.2.1
      (h.frozenJet v s.surface i z + d.frozen i z)) =
      (fun z => ((-(a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (insertion a z v.2.1 +
        (h.frozenJet v s.surface i z * a.G z + d.frozen i z * a.G z)))) := by
    funext z
    rw [Shot.sandwich,add_mul]
  rw [he]
  exact (hg.aestronglyMeasurable.mul
    (hv.aestronglyMeasurable.add ((ht.mul hg.aestronglyMeasurable).add
      (hu.mono_measure Measure.restrict_le_self)))).const_smul ((-(a.base^2)⁻¹:ℝ):ℂ)
end RawMotion

end Room
end Gauge
end Critical.Shield.Method.Vary
