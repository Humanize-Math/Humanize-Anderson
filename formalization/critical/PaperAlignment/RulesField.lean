import Critical.StripStage
import Critical.StripStateBox
import PaperAlignment.FieldComplete

/-! All tests drawn from the physical rules share a single velocity field.
The construction allows a later choice of the gauge, test and interval. -/
noncomputable section
namespace Critical.Trajectory.Rules
open Filter Set Topology Lifts Chart
open scoped ENNReal ContDiff
set_option maxHeartbeats 600000
variable {r : Rules} {N η a b V : ℝ} {n : ℕ}

structure PaperField (r : Rules) (N : ℝ) (n : ℕ) (η : ℝ) where
  velocity : StripPoint → Body
  smooth : ContDiff ℝ ∞ velocity
  compact : HasCompactSupport velocity
  derivatives : ∀ j : ℕ, ∃ B : ℝ, ∀ p, ‖iteratedFDeriv ℝ j velocity p‖ ≤ B
  speed : ∀ p, ‖Body.kinetic (velocity p)‖ ≤ moveCost r.K N r.δ
  matches_at : ∀ p ∈ r.domain N n, η ≤ p.2.1.2.1 →
    ∃ v ∈ (r.tests N n).good p, velocity (toPaper p) = physicalSpeed p.2.1.2.1 v

theorem Local.paper (h : r.Local N) (hn : activeStrip N n) (hp : 0 < N) (he : 0 < η) :
    Nonempty (PaperField r N n η) := by
  let D := r.domain N n ∩ {p : StripPoint | η ≤ p.2.1.2.1}
  obtain ⟨hd,hc⟩ := h n hn
  have hd' : IsCompact D := hd.inter_right (isClosed_le continuous_const (by fun_prop))
  have hl : (r.tests N n).LocalChoice D (velocities Body.kinetic (moveCost r.K N r.δ)) := by
    intro x hx
    obtain ⟨v,hv,hu⟩ := hc x hx.1
    exact ⟨v,hv,hu.filter_mono (nhdsWithin_mono _ inter_subset_left)⟩
  have hk : 0 < r.K := lt_of_lt_of_le (by norm_num) r.size
  have hv : 0 ≤ moveCost r.K N r.δ := by unfold moveCost; positivity
  obtain ⟨w,hw,hw',hdw,hs,hm,_⟩ := (r.tests N n).field hd' (fun _ hx => he.trans_le hx.2) hv hl
  exact ⟨⟨w,hw,hw',hdw,hs,fun p h₀ h₁ => hm p ⟨h₀,h₁⟩⟩⟩

namespace PaperField
variable (w : PaperField r N n η) {X : Type*} [PseudoMetricSpace X]
    {F : StripPoint → X} {p : StripPoint}
include w

theorem match_direction (hd : fromPaper p ∈ r.domain N n)
    (he : η ≤ (fromPaper p).2.1.2.1) (hp : 0 < p.2.1.2.1) :
    ∃ v ∈ (r.tests N n).good (fromPaper p),
      w.velocity p = physicalSpeed (Real.sqrt p.2.1.2.1) v ∧
      ‖Body.kinetic v‖ ≤ moveCost r.K N r.δ := by
  obtain ⟨v,hv,hu⟩ := w.matches_at _ hd he
  rw [toPaper_fromPaper hp] at hu
  refine ⟨v,hv,hu,?_⟩
  have hs := w.speed p
  rw [hu] at hs
  change ‖-Body.kinetic v‖ ≤ _ at hs
  rwa [norm_neg] at hs

theorem point (hd : fromPaper p ∈ r.domain N n)
    (he : η ≤ (fromPaper p).2.1.2.1) (hp : 0 < p.2.1.2.1)
    (hl : NearLip F (fromPaper p)) (ht : ∀ v ∈ (r.tests N n).good (fromPaper p),
      LocalRay F (fromPaper p) (direction v) V) :
    Filter.limsup (fun u : ℝ => dist (F (fromPaper (p+u • direction (w.velocity p))))
      (F (fromPaper p)) / |u|) (𝓝[≠] 0) ≤ V := by
  obtain ⟨v,hv,hu,_⟩ := w.match_direction hd he hp
  have h₀ : fromPaper (p+(0:ℝ) • direction (physicalSpeed (Real.sqrt p.2.1.2.1) v)) =
      fromPaper p := by simp
  have h := LocalRay.curve (F:=F) (V:=V) (by rw [h₀]; exact (ht v hv).backward)
    (by rw [h₀]; exact hl) (fromPaper_line hp v)
  rw [hu]
  rwa [h₀] at h

end PaperField
end Critical.Trajectory.Rules
