import Critical.TransitGateMate
import Critical.TransitGateInset
import Critical.TransitGateWindow

/-! A capped observation on the longer mesh supplies a strict bound
on the common earlier part. At the final insertion of the shorter
mesh use its jump bound. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalEarlyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x



theorem early_inward (h : Inward a P R A)
    (hs : Through a P y R) (hj : Face a y j)
    (hi : Face a t i) (ht : 10 ≤ y-t) :
    |heightAt a P i t| ≤ R*a.i.variance := by
  have he : i ≤ j := by
    by_contra! hji
    have hh := hj.inside.2.trans ((a.r.logPoint_mono hji).trans hi.inside.1)
    linarith only [ht,hh]
  obtain ⟨r⟩ := h.radial y hs j hj i he t hi.inside (by linarith only [ht])
  have hy : |heightAt a P j y/a.i.variance| ≤ 5*R := by
    rw [abs_div,abs_of_pos a.i.variance_pos,div_le_iff₀ a.i.variance_pos]
    exact hs j hj.bound y hj.inside le_rfl
  have h₀ : 10 ≤ Real.exp (2*(y-t)) := by
    linarith only [ht,Real.add_one_le_exp (2*(y-t))]
  rw [← div_le_iff₀ a.i.variance_pos,← show |heightAt a P i t/a.i.variance| =
    |heightAt a P i t|/a.i.variance by rw [abs_div,abs_of_pos a.i.variance_pos]]
  by_contra! hh
  have hp : 0 ≤ |heightAt a P i t/a.i.variance|-r.A/2-r.J := by
    linarith only [hh,h.large,r.spare]
  linarith only [mul_le_mul_of_nonneg_right h₀ hp,r.run.growth,hh,hy,h.large,r.spare]

theorem GateMate.through_early {b : Course (Space Ω) m.half} {U : ℝ} (e : GateMate a b)
    (h : Inward a P R A) (h' : Inward b P R U) (hk : 0 < a.r.k)
    (hs : Through b P y R) (hj : Face b y j)
    (ht : 10 ≤ y-t) : Through a P t R := by
  have he (i) (hi : i < a.r.k) (u) (hu : u ∈ a.r.arc i) (hl : u ≤ t) :
      |heightAt a P i u| ≤ R*a.i.variance := by
    rw [e.shared_height hi,e.cutoff]
    exact early_inward h' hs hj ⟨(e.shared _ hi).1,(e.shared _ hi).2.1 hu⟩
      (by linarith only [ht,hl])
  have hp := a.i.variance_pos
  have hr := h.large
  intro i hi u hu hl
  rcases hi.eq_or_lt with hEq|hi
  · subst i
    let i := a.r.k
    have hh (l) (hl' : l < i) (s) (ha : s ∈ a.r.arc l) :=
      he l hl' s ha (ha.2.trans ((a.r.logPoint_mono hl').trans (hu.1.trans hl)))
    have hw : withinCap a P (A*a.i.variance) i := fun l hl s ha =>
      (hh l hl s ha).trans_lt (mul_lt_mul_of_pos_right (by linarith only [hr,h.gap]) hp)
    have hu' : u = a.r.logPoint i := by
      rwa [a.r.last_arc,mem_singleton_iff] at hu
    subst u
    obtain ⟨j,hj,hf,_⟩ := show ∃ j, j < i ∧ Face a (a.r.logPoint i) j ∧
        Face b (a.r.logPoint i) j from ⟨_,e.first hk⟩
    have he' := h.reliable.1 i le_rfl (h.reliable.2 i le_rfl hw) j hj.le _ hf.inside hu
    have hv := hh j hj _ hf.inside
    have hd := (abs_sub_abs_le_abs_sub _ _).trans he'
    linarith only [hv,hd,mul_le_mul_of_nonneg_right hr hp.le,hp]
  exact (he i hi u hu hl).trans (mul_le_mul_of_nonneg_right (by linarith only [hr]) hp.le)

end Critical.Shield.Method.Vary
