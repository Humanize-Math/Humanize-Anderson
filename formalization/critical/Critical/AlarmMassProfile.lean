import Critical.AlarmMassRun
import Critical.AlarmTesting
import Critical.AlarmOrigin

/-! The actual screened constant mode on the retained physical prefix.
The time variable is the logarithm of the radius, not of its square.
At an insertion the two adjacent arcs use the incoming and outgoing
operators respectively. At the final cut there is no extra jump. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid}

def coefficient (G : KineticMatrix) := 2*Real.pi^2*Real.sqrt G.det

namespace Visit.Retained
variable (r : v.Retained)

def logRadius (j : ℕ) :=
  Real.log (Real.sqrt (if j ≤ r.k then v.p.r.t j else v.cut))

theorem log_first : r.logRadius 0 = Real.log (Real.sqrt v.p.τ) := by
  rw [logRadius,if_pos (Nat.zero_le _),v.p.r.start]

theorem log_last : r.logRadius (r.k+1) = Real.log (Real.sqrt v.cut) := by
  rw [logRadius,if_neg (Nat.not_succ_le_self _)]

theorem ordered (j : ℕ) (hj : j ≤ r.k) :
    r.logRadius j ≤ r.logRadius (j+1) := by
  rw [logRadius,if_pos hj,logRadius]
  apply Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _))
  apply Real.sqrt_le_sqrt
  split
  · exact (v.p.r.step j ((hj.trans r.prior).trans_lt v.inside)).1
  · exact (v.p.r.increasing hj (r.prior.trans v.inside.le)).trans r.start

def field (j : ℕ) (x : ℝ) (z : Z) : UnitTorusOperator := by
  classical
  let d := v.p.pre (min j r.k)
  let t := (Real.exp x)^2
  exact if h : Nonempty (Stage v.p.a (d.A z) t (10*s.δ)) then
      -d.V z + d.V z*(Classical.choice h).R*d.V z
    else 0

theorem field_eq (j : ℕ) (x : ℝ) (z : Z)
    (a : Stage v.p.a ((v.p.pre (min j r.k)).A z) ((Real.exp x)^2) (10*s.δ)) :
    let U := (v.p.pre (min j r.k)).V z
    r.field j x z = -U + U*a.R*U := by
  let h := Nonempty.intro a
  unfold field
  dsimp only
  rw [dif_pos h,(Classical.choice h).eqn.unique a.eqn]

theorem exists_field (h : Regular v.p) {j : ℕ} (hj : j ≤ r.k)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Z) :
    Nonempty (Stage v.p.a ((v.p.pre j).A z) ((Real.exp x)^2) (10*s.δ)) := by
  have hp := sq_pos_of_pos (Real.exp_pos x)
  apply Alarm.stage (v.p.pre j) z hp (mul_pos (by norm_num) s.pos)
  refine h.gap j ((hj.trans r.prior).trans_lt v.inside) _ ?_ ?_ z
  · have hb := Real.exp_le_exp.mpr hx.1
    rw [logRadius,if_pos hj,Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))] at hb
    exact (Real.sqrt_le_iff.mp hb).2
  · have hb := Real.exp_le_exp.mpr hx.2
    have hu : 0 < (if j+1 ≤ r.k then v.p.r.t (j+1) else v.cut) := by
      split
      · exact v.p.r.pos _
      · exact v.positive
    rw [logRadius,Real.exp_log (Real.sqrt_pos.mpr hu)] at hb
    have hw := (pow_le_pow_left₀ (Real.exp_pos x).le hb 2).trans_eq (Real.sq_sqrt hu.le)
    split at hw
    · exact hw
    · have he : j = r.k := by omega
      subst j
      exact hw.trans r.next.le

theorem final_field (j : ℕ) (hj : r.k ≤ j) :
    r.field j (r.logRadius (r.k+1)) = r.effective := by
  funext z
  have ht : (Real.exp (r.logRadius (r.k+1)))^2 = v.cut := by
    rw [r.log_last,Real.exp_log (Real.sqrt_pos.mpr v.positive),Real.sq_sqrt v.positive.le]
  unfold field
  dsimp only
  rw [min_eq_right hj,ht,dif_pos (Nonempty.intro (r.stage z))]
  rw [(Classical.choice (Nonempty.intro (r.stage z))).eqn.unique (r.stage z).eqn]
  rfl

def profile (j : ℕ) (x : ℝ) :=
  ProbabilityTheory.variance (Kernel.constant (r.field j x)) μ

theorem final_profile (j : ℕ) (hj : r.k ≤ j) :
    r.profile j (r.logRadius (r.k+1)) =
      ProbabilityTheory.variance (Kernel.constant r.effective) μ := by
  rw [profile,r.final_field j hj]

structure Dynamics (A : ℝ) where
  E : ℕ → ℝ → ℝ
  regular : ∀ j ≤ r.k, ContinuousOn (r.profile j) (Icc (r.logRadius j) (r.logRadius (j+1)))
  error : ∀ j ≤ r.k, ContinuousOn (E j) (Icc (r.logRadius j) (r.logRadius (j+1)))
  derivative : ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    HasDerivAt (r.profile j) ((r.profile j t)^2/A + E j t) t

variable {r} {A : ℝ}

def Dynamics.run (d : r.Dynamics A) : Mass.Run A (v.p.i.strength^2/v.p.i.length) where
  n := r.k+1
  time := r.logRadius
  B := r.profile
  E := d.E
  smooth i hi := by
    have hh := Nat.le_of_lt_succ hi
    exact ⟨r.ordered i hh,d.regular i hh,d.error i hh,d.derivative i hh⟩

theorem Dynamics.last_jump (d : r.Dynamics A) : d.run.jump r.k = 0 := by
  change |r.profile (r.k+1) (r.logRadius (r.k+1)) - r.profile r.k (r.logRadius (r.k+1))| = 0
  rw [r.final_profile _ (Nat.le_succ _),r.final_profile _ le_rfl,sub_self,abs_zero]

end Visit.Retained
end Critical.Shield.Alarm
