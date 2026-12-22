import PaperAlignment.PrefixSeed
import Critical.JointCellOrigin

/-! Initial moment control down to a fixed positive fraction of the
observation scale, without the logarithmic error in the threshold. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force
variable {i : ℕ} {l D A K : ℝ}

theorem start_thermal {σ : ℝ} (hσ : 0 < σ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W φ q m L B J a →
      let w := Real.exp (a.r.logPoint 0)
      ∀ {t : ℝ} (ht : 0 < t), σ*w^2 ≤ t → t ≤ w^2/16 →
        Arc.Band (supply P) ht w (courseField a 0 (a.r.logPoint 0)) n 0 C := by
  obtain ⟨D,hD,hp⟩ := Boot.thermal_price_point W φ m (L+1) B hσ hmv
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  obtain ⟨A,hA,hq⟩ := Boot.initial_heat W φ m (L+1) B hσ
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  refine ⟨4*(A+D+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*Real.pi),
    eventually_ge_atTop (2*(φ.radius+3))] with n hn hπ hε
  intro a ha ho
  subst n
  let hs : priorSafe a P 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  let b := visit ho.steps hs
  have heq : Boot.start b = a.r.logPoint 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  obtain ⟨c,hc,hstrength,hsize⟩ := starting_size ho hn
  have hm := (ho.control_stationary hmv (Nat.zero_le _) (a.r.arc_left 0)).1.meas
  rw [on_field ho.origin ho.steps hs (a.r.arc_left 0),← heq] at hm ⊢
  intro w t ht hlo hup n hn'
  have hw : 0 < w := Real.exp_pos _
  have hr (z : Space Ω) (f : UnitTorusL2) :
      unitTorusL2Conjugation (Boot.first b z f) = Boot.first b z (unitTorusL2Conjugation f) := by
    simp only [Boot.first,ContinuousLinearMap.add_apply,map_add,
      Scan.field_real (full b) ho.origin (Nat.zero_le _) (Boot.start_region b) z f,
      show unitTorusL2Conjugation ((b.p.pre 0).V z f) =
        (b.p.pre 0).V z (unitTorusL2Conjugation f) from ho.origin.real 0 z f]
  have hx := Arc.entries_quadratic hw (Boot.first_measurable hc hmv) hr
    (hp (v := b) hc hn hπ hε hstrength hsize ht hlo (by linarith only [hup,sq_nonneg w])) hn'
  have hy := hq (v := b) hc hε hstrength hsize ht hlo hup n hn'
  have hi := b.p.i.length_pos
  have he (z : Space Ω) : (full b).field 0 (Boot.start b) z = -(b.p.pre 0).V z + Boot.first b z := by
    rw [Boot.first,add_comm ((full b).field _ _ z),← add_assoc,neg_add_cancel,zero_add]
  refine (hy.add hx hw hn' (by positivity) (by positivity) hm he).mono hw (by positivity) ?_
  unfold Arc.budget
  change 4*(A*(Real.sqrt n/Real.sqrt b.p.i.length)+D*((1+(n:ℝ))/b.p.i.length)) ≤
    0 + 4*(A+D+1)*(Real.sqrt n / Real.sqrt b.p.i.length + (1+(n:ℝ))/b.p.i.length)
  have hr' : 0 ≤ Real.sqrt n/Real.sqrt b.p.i.length := by positivity
  have hl' : 0 ≤ (1+(n:ℝ))/b.p.i.length := by positivity
  linarith only [hr',hl',mul_nonneg hA hl',mul_nonneg hD hr']

end PointCut
end Critical.Shield.Method
