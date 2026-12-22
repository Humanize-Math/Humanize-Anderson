import Critical.TransitKeep
import Critical.TransitBalanceVisit

/-! A physical scan bound on the open arcs is enough. The jump of
the final insertion is paid for by one unit of the normalized cap. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitScanBoundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

variable {β N M R A H L B J : ℝ} {q : Plan β} {m : Method q.setup}
open MeanPath

variable {a : Course (Space Ω) m}
theorem reading_from_open (h : AdmissibleRecord W φ q m L B J a)
    (hr : 0 < R) (hH : H+1 ≤ R) (ha : 6*R ≤ A)
    (hd : RadialBound a P R A)
    (hu : withinCap a P (H*a.i.variance) a.r.k)
    (hj : ∀ j < a.r.k, priorSafe a P (j+1) →
      a.r.StepBound (heightAt a P) j a.i.variance) :
    |reading a P R A| ≤ R := by
  have hs : Stop a P (A*a.i.variance) a.r.k (a.r.logPoint a.r.k) := by
    refine ⟨le_rfl,a.r.arc_left _,?_,?_,fun h => (lt_irrefl _ h).elim⟩
    · intro i hi t ht
      exact (hu i hi t ht).trans_le (mul_le_mul_of_nonneg_right
        (by linarith only [hr,hH,ha]) a.i.variance_pos.le)
    intro t ht ht'
    rw [a.r.last_arc,mem_singleton_iff] at ht
    exact (not_lt.mpr ht.ge ht').elim
  have hk := Half.steps h.origin
  let j := a.r.k - 1
  have he : j+1 = a.r.k := Nat.sub_add_cancel hk
  have hv : j < a.r.k := he.le
  have hp := (hd _ _ hs).1
  have hj' := hj j hv (by rw [he];exact hp)
  unfold Mesh.StepBound at hj'
  have hb := hu j hv _ (a.r.arc_right j)
  rw [he] at hj' hb
  rw [hs.reading_eq]
  have hl : |heightAt a P a.r.k (a.r.logPoint a.r.k) / a.i.variance| ≤ R := by
    rw [abs_div,abs_of_pos a.i.variance_pos,div_le_iff₀ a.i.variance_pos]
    have hm := abs_sub_abs_le_abs_sub (heightAt a P a.r.k (a.r.logPoint a.r.k))
      (heightAt a P j (a.r.logPoint a.r.k))
    linarith only [hb,hj',hm,mul_le_mul_of_nonneg_right hH a.i.variance_pos.le]
  rw [Cap.clip,min_eq_right (by linarith only [(abs_le.mp hl).2,hr]),
    max_eq_right (by linarith only [(abs_le.mp hl).1,hr])]
  exact hl

theorem scan_jumps (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m} {J : ℝ}, a.i.length = N →
      AdmissibleRecord W φ q m 2 B J a →
      ∀ j < a.r.k, priorSafe a P (j+1) → a.r.StepBound (heightAt a P) j a.i.variance := by
  filter_upwards [post_scalar W φ m (2+1) B hm,eventually_ge_atTop (1:ℝ)] with N hp hn
  intro a J he h j hj hs
  subst N
  refine (hp a rfl h.origin j hj hs).trans (le_trans ?_ (inv_le_pair h.corridor))
  exact pow_le_of_le_one (inv_nonneg.mpr a.i.length_pos.le) (inv_le_one_of_one_le₀ hn)
    (by decide)

end Critical.Shield.Method.Vary
