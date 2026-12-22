import Critical.RadialReading
import Critical.CapHistory

/-! Continuation through the old radius. It suffices to compare the
two measurements at a prospective early exit and at the common face. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialTransferFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}



variable {R u y₀ : ℝ}

/-- The transported mean is observed with the old rule. For a possible
early exit we only need one comparison with a point on that rule. -/
structure Transfer (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R A u y₀ : ℝ) where
  old : ℝ
  hold : Cap.Hold R u old a.i.variance
  exactOld : hold.a₁ = old
  compare : ∀ j x, Stop a P (A*a.i.variance) j x → priorSafe a P j → x ≤ y₀ →
    ∃ z t : ℝ, Nonempty (Cap.Radial R a.i.variance z old t) ∧
      |heightAt a P j x - z| ≤ R/20*a.i.variance
  common : ∀ j x, Stop a P (A*a.i.variance) j x → priorSafe a P j → ∀ i ≤ j,
    y₀ ∈ a.r.arc i → y₀ ≤ x → |heightAt a P i y₀ - old| ≤ R/20*a.i.variance

namespace Transfer
variable (h : Transfer a P R A u y₀)

theorem old_bound (hu : |u| ≤ R) : |h.old / a.i.variance| ≤ 4*R :=
  h.hold.reset.small hu

include h in
theorem reach (hR : 0 < R) (hA : 6*R ≤ A) (hu : |u| ≤ R)
    (hs : Stop a P (A*a.i.variance) j x) (ht : priorSafe a P j) (hj : j < a.r.k) :
    y₀ < x := by
  by_contra! hle
  obtain ⟨z,t,⟨r⟩,he⟩ := h.compare _ _ hs ht hle
  have hh := r.run.interior (h.old_bound hu) (by linarith only [r.cost,hR])
  have hv := a.i.variance_pos
  rw [abs_div,abs_of_pos hv,div_lt_iff₀ hv] at hh
  have hx := (mul_le_mul_of_nonneg_right hA hv.le).trans (hs.exit hj)
  linarith only [hx,hh,he,abs_sub_abs_le_abs_sub (heightAt a P j x) z,mul_pos hR hv]

def hold_at (hs : Stop a P (A*a.i.variance) j x) (ht : priorSafe a P j)
    (hi : i ≤ j) (hy : y₀ ∈ a.r.arc i) (hx : y₀ ≤ x) :
    Cap.Hold R u (heightAt a P i y₀) a.i.variance :=
  { h.hold with
    scheme := by
      rw [h.exactOld]
      exact h.common _ _ hs ht _ hi hy hx }

end Transfer
end MeanPath
end Critical.Shield.Method
