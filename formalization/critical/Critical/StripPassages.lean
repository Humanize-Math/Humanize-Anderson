import Critical.StripDescent
import Critical.StripAlong

/-! The induction on retained shooting intervals only needs pointwise
estimates for a single mass. The ODE gives the required continuity on
any such interval regardless of how its endpoints are selected. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Shooting MeanPath
variable {i : Cutoff} {k n : ℕ} {b : MassBox φ} {t : Launch W i b} {A : ℝ}

namespace Arrived

theorem restrict {c : ℕ → ℝ → Course (Space Ω) m}
    (h : Arrived t c A n D) {S : Set ℝ} (hs : S ⊆ D) :
    Arrived t c A n S :=
  ⟨hs.trans h.domain,fun z hz => h.first z (hs hz),fun z hz => h.stop z (hs hz),
    fun z hz => h.actual z (hs hz),fun z hz => h.margin z (hs hz),
    fun l hl z hz => h.values l hl z (hs hz),fun l hl z hz => h.past l hl z (hs hz)⟩

end Arrived

namespace Descent
variable (p : Descent W φ m B i k)

def Step (t : Launch W i b) (J A : ℝ) : Prop :=
  ∀ n < i.last+1-k, ∀ z, Arrived t p.observations A n {z} →
    Trajectory.Body.Safe β J (i.stopLength (n+1)) (p.body (n+1) z) ∧
    Nonempty (Transfer (p.observations n z) P b.B A
      ((t.plan p.observations A 0).F n z) (-β*i.stopLength n))

variable {p}

theorem Step.passages (h : p.Step t J A) : Passages t p.observations 2 B J A k := by
  intro n hn I _ ha
  have hh (z) (hz : z ∈ points I) := h n hn z (ha.restrict (singleton_subset_iff.mpr hz))
  refine ⟨fun z _ => p.times hn z,?_,?_,fun z hz => (hh z hz).2⟩
  · intro z hz
    rw [p.at_step hn]
    exact (p.gauge n hn).valid (hh z hz).1
  · simp only [p.at_step hn]
    exact (p.gauge n hn).series (p.continuous _).continuousOn (fun z hz => (hh z hz).1)

end Descent
end Critical.Shield.Method.Vary
