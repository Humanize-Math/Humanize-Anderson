import Critical.TransitHeatWindow
import Critical.TransitCloudRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

variable {i : ℕ}

theorem first_full (s : Gauge W φ m B A) (hi : i+1 < s.grid.k) :
    s.grid.firstFace (s.grid.logPoint (i+1)) = i := by
  let r := s.grid
  have ha := r.logPoint_mono (Nat.zero_le (i+1))
  have hb := r.logPoint_mono hi.le
  refine le_antisymm (r.first_le le_rfl) (le_of_not_gt fun h => ?_)
  have hc := (r.first_spec ha hb).2.2
  have hd : r.logPoint (i+1) ≤ r.logPoint i :=
    hc.trans (r.logPoint_mono (show r.firstFace (r.logPoint (i+1))+1 ≤ i from h))
  have he : r.t i < r.t (i+1) := by
    rw [← r.full i hi]
    exact lt_mul_of_one_lt_left (r.pos _) (lt_add_of_pos_right _ q.setup.ratio)
  rw [Mesh.logPoint,Mesh.logPoint,min_eq_left hi.le,min_eq_left ((Nat.le_succ i).trans hi.le)] at hd
  exact (not_le.mpr (Real.log_lt_log (Real.sqrt_pos.mpr (r.pos _))
    (Real.sqrt_lt_sqrt (r.pos _).le he))) hd

def full_trial (s : Gauge W φ m B A) (hi : i+1 < s.grid.k) :
    s.Shot (s.grid.logPoint (i+1)) :=
  ⟨(s.grid.first_spec (s.grid.logPoint_mono (Nat.zero_le _)) (s.grid.logPoint_mono hi.le)).1,
    by rw [first_full s hi]; exact s.grid.arc_right _⟩

namespace Room

variable (h : s.Room w) {v : Input} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}
  {D : ℝ} (hi : i+1 < s.grid.k) (hj : j < s.grid.k)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "p₀" => s.full_trial hi

theorem heat_safe {k : ℕ} (hk : i ≤ k) : h.safe k ⊆ h.safe i := by
  intro z hz h'
  apply hz
  rcases h' with h'|h'
  · exact Or.inl h'
  obtain ⟨l,hl,h'⟩ := mem_iUnion₂.mp h'
  exact Or.inr (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr
    ((Finset.mem_range.mp hl).trans_le hk),h'⟩)

def faceKernel (h : s.Room w) (hi : i < s.grid.k) (v : Input)
    (U : ℕ → (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :=
  sandwich (h.faceContact hi) z v.2.1 (combined h v U z i)

theorem face_window (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (ht : (p₀).Points h v (U i) D) (c : UnitTorus) {R : ℝ} (hR : 0 < R) :
    Cost ((ν₀).restrict (h.safe i))
      (fun z => localEnergy (warm_pos (s.grid.pos (i+1)))
        (h.faceKernel (Nat.lt_of_succ_lt hi) v U z) c R) ((8*R)^4*D/t₁^3) := by
  have hp := ht.window hw c hR
  have he : h.contact (p₀).bound (p₀).arc = h.faceContact (Nat.lt_of_succ_lt hi) := by
    have hh : ∀ {l} (hl : l ≤ s.grid.k)
        (hy : s.grid.logPoint (i+1) ∈ s.grid.arc l), l = i →
        h.contact hl hy = h.faceContact (Nat.lt_of_succ_lt hi) := by
      intro l hl hy he
      subst l
      rfl
    exact hh _ _ (s.first_full hi)
  have he' : (p₀).terminal h v ((p₀).shiftedJet h v (U i)) =
      h.faceKernel (Nat.lt_of_succ_lt hi) v U := by
    funext z
    unfold Shot.terminal Shot.shiftedJet faceKernel Shot.combined
    rw [he,s.first_full hi]
  rw [he',he,s.first_full hi] at hp

  simpa only [h.face_time (Nat.lt_of_succ_lt hi)] using hp


end Room

end Gauge
end Critical.Shield.Method.Vary
