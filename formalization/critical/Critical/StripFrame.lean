import Critical.StripSensors
import Critical.StripAnchor

/-! Follow an arbitrary admissible segment, with the original anchor
held fixed even if the segment starts strictly inside a piece. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


namespace StripChain
variable [CompleteSpace E] (p : StripChain E a b) (x : E) {j : ℕ}

def frame (j : ℕ) (t : ℝ) : ℝ × E × E := (t,p.piece x j t,p.node x j)

theorem frame_deriv (ht : t ∈ p.arc j) :
    HasDerivAt (p.frame x j) (direction ((p.field j).joint (p.frame x j t))) t :=
  (hasDerivAt_id' t).prodMk ((p.solves x ht).prodMk (hasDerivAt_const t (p.node x j)))

theorem at_start (j) : p.frame x j (p.time j) = (p.time j,p.node x j,p.node x j) := by
  rw [frame,p.left]

theorem at_end (j) :
    p.frame x j (p.time (j+1)) = (p.time (j+1),p.node x (j+1),p.node x j) := rfl

theorem transport {X : Type*} [PseudoMetricSpace X] {u v V : ℝ} {F : ℝ × E × E → X}
    (hs : Icc u v ⊆ p.arc j)
    (hl : ∀ t ∈ Icc u v, NearLip F (p.frame x j t))
    (hr : ∀ t ∈ Ico u v, LocalRay F (p.frame x j t)
      (direction ((p.field j).joint (p.frame x j t))) V) :
    Slow (F ∘ p.frame x j) u v V :=
  slow_of_rays (d := fun t => direction ((p.field j).joint (p.frame x j t)))
    (fun _ ht => p.frame_deriv x (hs ht)) hl (fun t ht => (hr t ht).ray)

theorem variation (s : Sensors E) (i : s.ι) {D : Set (ℝ × E × E)}
    (hw : s.Works D (p.field j))
    (hl : ∀ y ∈ D ∩ s.use i, NearLip (s.read i) y)
    {u v : ℝ} (hu : p.time j ≤ u) (hv : v ≤ p.time (j+1)) (h : u ≤ v)
    (hs : MapsTo (p.frame x j) (Icc u v) (D ∩ s.use i)) :
    dist (s.read i (p.frame x j v)) (s.read i (p.frame x j u)) ≤ s.rate i * (v-u) := by
  refine (p.transport x (j := j) (F := s.read i) (V := s.rate i) (Icc_subset_Icc hu hv)
    (fun _ ht => hl _ (hs ht)) ?_).cost h
  intro t ht
  have hh := hs (Ico_subset_Icc_self ht)
  exact (hw _ hh.1).2 i hh.2

end StripChain
end Critical.Trajectory
