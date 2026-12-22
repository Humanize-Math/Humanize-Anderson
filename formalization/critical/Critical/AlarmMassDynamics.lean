import Critical.AlarmMassGenerator
import Critical.AlarmMassCosts

/-! No differentiability or absolute continuity hypothesis is imposed on
the variance. The only analytic remainder is the deviation of its two
contracted slots from the diagonal contraction at the current radius. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {M : ℝ}

namespace Visit.Retained
open Mass
variable (r : v.Retained) (h : v.p.Origin W φ L B)

def residual (A : ℝ) (j : ℕ) (x : ℝ) :=
  Moment.drift (law P : Measure (Space Ω)) (r.X j x) (r.Y j x) -
    (r.profile j x)^2/A

include h in
theorem regularity (A : ℝ) (j : ℕ) (hj : j ≤ r.k) :
    ContinuousOn (r.profile j) (Icc (r.logRadius j) (r.logRadius (j+1))) ∧
    ContinuousOn (r.residual A j) (Icc (r.logRadius j) (r.logRadius (j+1))) ∧
    ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
      HasDerivAt (r.profile j) ((r.profile j t)^2/A + r.residual A j t) t := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference j
  have hd : (v.p.pre j).ref.D = v.p.a.D := by
    rw [ha,hk,matrixKinetic_eq_heat]
  have hu := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  let x := r.xMoment h.regular hj hd hc hu
  let y := r.yMoment h.regular hj hd hc hu
  have hh : ContinuousOn (r.profile j) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    x.variance_cont
  refine ⟨hh,(x.drift_cont y).sub ((hh.pow 2).div_const A),?_⟩
  intro t ht
  rw [residual,← add_sub_assoc,add_comm,add_sub_cancel_right]
  exact x.variance_deriv y (fun _ hx => r.mode_deriv h.regular hj hd hx) ht

def dynamics (A : ℝ) (h : v.p.Origin W φ L B) : r.Dynamics A where
  E := r.residual A
  regular j hj := (r.regularity h A j hj).1
  error j hj := (r.regularity h A j hj).2.1
  derivative j hj := (r.regularity h A j hj).2.2

structure Bounds (A H : ℝ) : Prop where
  initial : |r.profile 0 (r.logRadius 0) - v.p.i.strength^2/v.p.i.length| ≤ H
  insertion : ∀ j < r.k, |r.profile (j+1) (r.logRadius (j+1)) -
    r.profile j (r.logRadius (j+1))| ≤ H/v.p.i.length
  bulk : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |r.residual A j t| ≤ H/v.p.i.length + H * Real.exp (-(t-r.logRadius 0)) +
      H * Real.exp (-(r.logRadius (r.k+1)-t))

include h in
theorem costs {A H : ℝ} (hb : r.Bounds A H) :
    (r.dynamics A h).run.Costs H v.p.i.length := by
  refine ⟨hb.initial,?_,fun j hj => hb.bulk j (Nat.le_of_lt_succ hj)⟩
  intro j hj
  change j < r.k+1 at hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with he|hl
  · subst j
    rw [Dynamics.last_jump]
    exact div_nonneg ((abs_nonneg _).trans hb.initial) v.p.i.length_pos.le
  · exact hb.insertion j hl

end Visit.Retained

theorem MassData.of_bounds (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (K : ℝ) (p : ℕ)
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (step n).Bounds (coefficient (G n)) (Mass.rate K p (length b n)/length b n)) :
    MassData step := by
  refine MassData.of_costs step h hl hG K p ?_
  filter_upwards [hc] with n hn
  exact ⟨hn.1,_,(step n).costs (h n) hn.2⟩

end Critical.Shield.Alarm
