import Critical.JointCellPrior
import Critical.JointCellBoot
import Critical.JointCellLinearPrice

/-! Enter the first arc from the resampled Gaussian field, and all
later arcs from the incoming field plus the preceding decision. -/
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

theorem initial_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W φ q m L B J a →
      Entry (supply P) (courseField a 0 (a.r.logPoint 0)) (a.r.logPoint 0) n C := by
  obtain ⟨D,hD,hp⟩ := Boot.initial_price_point W φ m (L+1) B hmv
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  obtain ⟨A,hA,hq⟩ := Boot.initial_linear W φ m (L+1) B
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  obtain ⟨K,hK,hu⟩ := uniform_entries W φ m L B J
  refine ⟨4*(A+D)+K,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*Real.pi),
    eventually_ge_atTop (2*(φ.radius+3))] with n hu' hn hπ hε
  intro a ha ho
  subst n
  let hs : priorSafe a P 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  let b := visit ho.steps hs
  have heq : Boot.start b = a.r.logPoint 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  obtain ⟨c,hc,hstrength,hsize⟩ := starting_size ho hn
  have hm := (ho.control_stationary hmv (Nat.zero_le _) (a.r.arc_left 0)).1.meas
  have h₀ := hu' rfl ho (Nat.zero_le _) (a.r.arc_left 0)
  rw [on_field ho.origin ho.steps hs (a.r.arc_left 0),← heq] at hm h₀ ⊢
  refine Entry.combine (V := fun z => -(b.p.pre 0).V z) (U := Boot.first b)
    hn hA hD hK.le (Boot.first_measurable hc hmv) hm ?_ ?_
    (hq (v := b) hc hn hε hstrength hsize)
    (hp (v := b) hc hn hπ hε hstrength hsize 8) h₀
  · intro z f
    simp only [Boot.first,ContinuousLinearMap.add_apply,map_add,
      Scan.field_real (full b) ho.origin (Nat.zero_le _) (Boot.start_region b) z f,
      show unitTorusL2Conjugation ((b.p.pre 0).V z f) =
        (b.p.pre 0).V z (unitTorusL2Conjugation f) from ho.origin.real 0 z f]
  · intro z
    change (full b).field 0 (Boot.start b) z = _
    rw [Boot.first,add_comm ((full b).field _ _ z),← add_assoc,neg_add_cancel,zero_add]

theorem pulse_entries (ho : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hi : i+1 < a.r.k) (hs : priorSafe a P (i+1)) (hn : 1 ≤ a.i.length)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hV : Entry (supply P) (courseField a i (a.r.logPoint (i+1))) (a.r.logPoint (i+1))
      a.i.length A)
    (hU : PointPrice (supply P) (pulseField a i) (Real.exp (a.r.logPoint (i+1))) a.i.length D 8)
    (hT : ∀ p, Arc.Entries (supply P) p (peeling (a.r.logPoint (i+1)))
      (Real.exp (a.r.logPoint (i+1))) (courseField a (i+1) (a.r.logPoint (i+1))) K) :
    Entry (supply P) (courseField a (i+1) (a.r.logPoint (i+1))) (a.r.logPoint (i+1))
      a.i.length (4*(A+D)+K) := by
  have h₀ := (ho.control_stationary hmv hi.le (a.r.arc_left (i+1))).1.meas
  have h₁ := (ho.control_stationary hmv (Nat.le_of_succ_le hi.le) (a.r.arc_right i)).1.meas
  refine Entry.combine (U := pulseField a i) hn hA hD hK (fun f => (h₀ f).sub (h₁ f)) h₀ ?_ ?_ hV hU hT
  · intro z f
    have hr {u : ℕ} (hj : u < a.r.k) (hs' : priorSafe a P u) (hx : a.r.logPoint (i+1) ∈ a.r.arc u) :
        unitTorusL2Conjugation (courseField a u (a.r.logPoint (i+1)) z f) =
          courseField a u (a.r.logPoint (i+1)) z (unitTorusL2Conjugation f) := by
      rw [on_field ho.origin hj hs' hx]
      exact Scan.field_real (full (visit hj hs')) ho.origin (le_refl u) (on_track hj hs' hx) z f
    simp only [pulseField,ContinuousLinearMap.sub_apply,map_sub,hr hi hs (a.r.arc_left _),
      hr (Nat.lt_of_succ_lt hi) (fun u hu => hs u (hu.trans (Nat.lt_succ_self _))) (a.r.arc_right i)]
  · intro z
    unfold pulseField
    abel

end PointCut
end Critical.Shield.Method
