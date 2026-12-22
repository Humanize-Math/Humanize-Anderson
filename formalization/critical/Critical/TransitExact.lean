import Critical.TransitBound
import Critical.TransitAccess

/-! The mass reading is exact whenever the clock and the kinetic
matrix pass their tests. The proof applies to every displaced mass
at once and requires no bound on its displacement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitExactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

theorem installed_top (J : ℝ) (i : Cutoff) (x : ℝ) :
    Record.Box.InRange d.s.β z.D i.last ((p.installed f A z J).record i x i.last) := by
  rw [installed,upper_unchanged,laid_upper]
  exact p.snapshot_last z.matrix _ _

theorem installed_read (hb : 0 < B) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ (i : Cutoff) (x : ℝ),
      v.point j (v.record i x j) = v.point j (p.snapshot z.D i x j) →
      Method.RecordValid d s (v.point j (v.record i x j)) →
      v.stored i x j = v.marker φ W d B s m j (v.record i x j) := by
  intro v
  filter_upwards [v.marker_uniform φ W d B s m hb] with j hj
  intro i x he hv
  rw [he] at hv
  rw [v.marker_identical φ W d B s m he]
  change (p.installed f A z J).stored i x j = _
  rw [installed,mount_read,laid_read]
  exact v.marker_read φ W d B s m (hj _ hv)

theorem installed_uniform {u : ℝ} (hb : 0 < B)
    (hm : ∀ v, p.Mounted v u J A f) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x : ℝ, ∀ l, j ≤ l → l ≤ i.last →
      v.Guard i x l →
      v.stored i x l = v.marker φ W d B s m l (v.record i x l) := by
  intro v
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (p.installed_read f A z (J := J) hb)
  filter_upwards [v.guarded_valid d s u (p.installed_top f A z J),
    eventually_ge_atTop k,eventually_ge_atTop j₀] with j hj h₁ h₂
  filter_upwards [hj,hm v,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)] with i hi ht hL
  intro x l hl hf hg
  have hk := h₁.trans hl
  refine h₀ l (h₂.trans hl) i x (p.installed_point f A z hL hk hf ?_) (hi x l hl hf hg)
  rintro hlt rfl
  have hu := hk.trans_lt hlt
  rw [p.vertex_interior hL hu _ hlt]
  exact (ht hL hu l hk hlt).1.toInside

end Batch
end Critical.Shield.Method.Vary
