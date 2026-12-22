import Critical.TransitArcMargin
import Critical.AlarmBridgeRide

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shortArcMarginInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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




/-- At the final radius a shorter mesh may perform another insertion.
At least one face covering each time still comes from the longer mesh. -/
def FaceMargin (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R : ℝ) : Prop :=
  ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j,
    ∃ i ≤ j, t ∈ a.r.arc i ∧ |heightAt a P i t| ≤ (9*R/2)*a.i.variance

private theorem earlier_face {τ τ' : ℝ} (r : Mesh q.setup N τ) (p : Mesh q.setup M τ')
    (he : τ = τ') (hj : j ≤ r.k) (hx : t ∈ r.arc j) (hu : t ≤ p.logPoint p.k) :
    ∃ i ≤ j, i ≤ p.k ∧ (∀ l ≤ i, r.t l = p.t l) ∧ t ∈ r.arc i ∧ t ∈ p.arc i := by
  subst τ'
  exact r.aligned p hj hx hu

theorem faceMargin_of_sync {b : Course (Space Ω) m}
    (h : Sync a b) (ha : a.r.logPoint a.r.k ≤ y) (hb : y ≤ b.r.logPoint b.r.k)
    (hu : Margin b P y R) : FaceMargin a P R := by
  intro j hj t ht
  have hn := ht.2.trans ((a.r.log_terminal _).trans ha)
  obtain ⟨i,hi,hi',he,hx,hy⟩ := earlier_face a.r b.r h.start hj ht (hn.trans hb)
  refine ⟨i,hi,hx,?_⟩
  have hh : heightAt a P i t = heightAt b P i t := by
    unfold heightAt courseField
    rw [h.symbol,h.phase i he]
  rw [hh,h.input]
  exact hu i hi' t hy hn

theorem FaceMargin.read {V : ℝ} (h : FaceMargin a P V) (ht : Tie a P)
    (hd : RadialBound a P R A) (hr : 0 < R) (hu : 9*V/2+1 < R)
    (hs : AdmissibleRecord W φ q m L B J a) : |reading a P R A| < R := by
  obtain ⟨j,t,hj⟩ := stop_exists (P:=P) hs (A*a.i.variance)
  obtain ⟨i,hi,hx,he⟩ := h j hj.bound t hj.inside
  have hb := ht j hj.bound (hd j t hj).1 i hi t hx hj.inside
  have hp := a.i.variance_pos
  have hh : |heightAt a P j t / a.i.variance| < R := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp]
    have hm := mul_lt_mul_of_pos_right hu hp
    have hc := abs_sub_abs_le_abs_sub (heightAt a P j t) (heightAt a P i t)
    linarith only [hm,he,hb,hc]
  rw [hj.reading_eq,Cap.clip,min_eq_right (by linarith only [hr,abs_lt.mp hh]),
    max_eq_right (by linarith only [hr,abs_lt.mp hh])]
  exact hh

end Critical.Shield.Method.Vary
