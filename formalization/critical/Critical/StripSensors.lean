import Critical.StripLocalRay
import Critical.StripExtend

/-! Simultaneous estimates, including location-dependent measurement
windows. A test remains in the list only where its measurement is allowed.
No norm or differentiable structure is needed on its output. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


def direction (d : E) : ℝ × E × E := (1,d,0)

structure Sensors (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ι : Type
  X : ι → Type
  metric : ∀ i, PseudoMetricSpace (X i)
  read : ∀ i, ℝ × E × E → X i
  use : ι → Set (ℝ × E × E)
  rate : ι → ℝ
  allowed : ℝ × E × E → Set E
  convex : ∀ x, Convex ℝ (allowed x)

attribute [instance] Sensors.metric

namespace Sensors
variable (s : Sensors E) {D : Set (ℝ × E × E)} {U : Set E}

def good (x : ℝ × E × E) : Set E :=
  {d | d ∈ s.allowed x ∧ ∀ i, x ∈ s.use i →
    LocalRay (s.read i) x (direction d) (s.rate i)}

theorem convex_good (x) : Convex ℝ (s.good x) := by
  intro u hu v hv a b ha hb ht
  refine ⟨s.convex x hu.1 hv.1 ha hb ht,?_⟩
  intro i hi
  have hh := ((hu.2 i hi).smul ha).add ((hv.2 i hi).smul hb)
  have he : a • direction u + b • direction v = direction (a • u + b • v) := by
    ext <;> simp [direction,ht]
  rw [← add_mul,ht,one_mul,he] at hh
  exact hh

def LocalChoice (D : Set (ℝ × E × E)) (U : Set E) : Prop :=
  ∀ x ∈ D, ∃ d ∈ U, ∀ᶠ y in 𝓝[D] x, d ∈ s.good y

def Works (D : Set (ℝ × E × E)) (v : StripField E) : Prop :=
  ∀ x ∈ D, v.joint x ∈ s.good x

theorem choose_field [FiniteDimensional ℝ E] (hD : IsCompact D) (hU : Convex ℝ U)
    (hz : 0 ∈ U) (hs : s.LocalChoice D U) :
    ∃ v : StripField E, v.Smooth ∧ (∀ x, v.joint x ∈ U) ∧ s.Works D v :=
  StripField.extend hD hU hz s.good s.convex_good hs

end Sensors
end Critical.Trajectory
