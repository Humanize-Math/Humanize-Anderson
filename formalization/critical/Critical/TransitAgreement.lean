import Critical.TransitChart

/-! The short reading and the physical coordinates are taken
at the same vertex. This includes the shooting midpoint, whose
record is refitted separately. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitAgreementInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem installed_last (J u : ℝ) : (p.installed f A z J).LastRecord d u := by
  intro R _
  refine ⟨z.D,z.matrix,Eventually.of_forall ?_⟩
  intro i b _
  dsimp only [installed]
  rw [upper_unchanged,laid_upper]
  exact p.snapshot_last z.matrix _ _

theorem installed_agree (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j ≤ i.last)
    (hs : j < i.last → x = (p.plan f A i).base → Inside (scale j) (p.vertexState i x j)) :
    state j ((p.installed f A z J).record i x j) = state j (p.snapshot z.D i x j) := by
  rcases hl.eq_or_lt with he | hv
  · subst j
    rw [installed,upper_unchanged,laid_upper]
    rfl
  have hk := hj.trans_lt hv
  have he := p.vertex_interior hi hk x hv
  rw [snapshot,if_neg hv.ne]
  by_cases hx : x = (p.plan f A i).base
  · have hs' := hs hv hx
    rw [pack_id hs']
    subst x
    rw [he] at hs' ⊢
    exact state_inverse _ hs' (p.mounted_point f A _ hi hk hj hv)
  rw [installed,p.other_unchanged f A _ _ _ hx,he]
  have hw : 1 ≤ i.length ∧ k < i.last ∧ k ≤ j ∧ j < i.last := ⟨hi,hk,hj,hv⟩
  simp only [laid,dif_pos hw]
  rfl

theorem installed_point (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j ≤ i.last)
    (hs : j < i.last → x = (p.plan f A i).base → Inside (scale j) (p.vertexState i x j)) :
    let v := p.installed f A z J
    v.point j (v.record i x j) = v.point j (p.snapshot z.D i x j) := by
  exact (state_record _ _).symm.trans ((congrArg (Trajectory.Body.record (scale_pos j))
    (p.installed_agree f A z (J := J) hi hj hl hs)).trans (state_record _ _))

end Batch
end Critical.Shield.Method.Vary
