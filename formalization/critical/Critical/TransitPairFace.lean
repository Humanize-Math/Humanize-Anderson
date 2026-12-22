import Critical.TransitFacePrice
import Critical.RollingInclusive

/-! The first face at the terminal time can precede one final zero-length
step. Charge both possible jumps before comparing stopped observations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPairFaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {D' ζ V E : ℝ}



private theorem first_height (hL : 1 ≤ a.i.length)
    (hc : |2*Real.pi^2/a.i.variance-a.i.length| ≤ a.i.length/8)
    (hj : j < a.r.k) (ht : a.r.logPoint a.r.k ∈ a.r.arc j)
    (hp : ∀ l < a.r.k, let X := a.r.logPoint (l+1)
      |heightAt a P (l+1) X - heightAt a P l X| ≤ (a.i.length⁻¹)^3) :
    |heightAt a P j (a.r.logPoint a.r.k) - heightAt a P a.r.k (a.r.logPoint a.r.k)| ≤
      2*a.i.variance := by
  have hv : a.i.length⁻¹ ≤ a.i.variance := by
    rw [← one_div]
    exact StripChain.endpoint_lower a.i.length_pos (by linarith only [hc,hL])
  have hd : (a.i.length⁻¹)^3 ≤ a.i.variance :=
    (pow_le_of_le_one (inv_nonneg.mpr a.i.length_pos.le) (inv_le_one_of_one_le₀ hL)
      (by decide : (3:ℕ) ≠ 0)).trans hv
  have he := le_antisymm ht.2 (a.r.log_terminal (j+1))
  have hh := hp j hj
  dsimp only at hh
  rw [← he] at hh
  rw [abs_sub_comm]
  rcases Nat.eq_or_lt_of_le hj with hx|hx
  · rw [show j+1 = a.r.k from hx] at hh
    linarith only [hh,hd,a.i.variance_pos]
  have hi : j+2 = a.r.k := by
    by_contra hn
    have hu : j+1+1 < a.r.k := by omega
    exact (not_lt.mpr ht.2) ((a.r.log_rise hu).trans_le (a.r.log_terminal _))
  have h₂ := hp (j+1) hx
  dsimp only at h₂
  rw [hi] at h₂
  exact (abs_sub_le _ (heightAt a P (j+1) (a.r.logPoint a.r.k)) _).trans
    (by linarith only [hh,h₂,hd])

theorem GateMate.small_face {b : Course (Space Ω) m.half} (h : GateMate a b)
    (hL : 1 ≤ a.i.length)
    (hc : |2*Real.pi^2/a.i.variance-a.i.length| ≤ a.i.length/8)
    (ht : a.r.logPoint a.r.k = y) (hr : 80 ≤ R)
    (hu : CutSignal b P (2*R) y u)
    (hf : GateFace W φ m B (4*(2*R)) a)
    (hs : Half.Small P ((3/2)*R) a)
    (ha : ∀ i ≤ a.r.k, ContinuousOn (heightAt a P i) (a.r.arc i)) :
    |u| ≤ 7/8*(2*R) := by
  subst y
  have hp : 0 < (3/2)*R := by linarith only [hr]
  have hb := hs.below hp ha
  obtain ⟨ho,_,hjump⟩ := hf (fun j hj _ t hm => (hb _ hj.le t hm).trans
    (mul_lt_mul_of_pos_right (by linarith only [hr]) a.i.variance_pos))
  obtain ⟨hi,hf,hg⟩ := h.first (Half.steps ho)
  obtain ⟨i,t,hstop,rfl⟩ := hu
  have hij := hstop.earlier.trans_lt hi
  have he : t ∈ a.r.arc i := by
    refine ⟨(h.shared _ hij).2.2.1.le.trans hstop.face.inside.1,?_⟩
    rcases hstop.earlier.eq_or_lt with he|hl
    · rw [he]
      exact hstop.time.trans hf.inside.2
    rw [(h.shared _ (lt_of_le_of_lt hl hi)).2.2.1]
    exact hstop.face.inside.2
  rw [← h.shared_height hij,← h.cutoff]
  rcases hstop.alternative with ⟨rfl,rfl⟩|hh
  · have hx := first_height hL hc hi hf.inside hjump
    have hy := hs.actual hp ha
    unfold Half.Small at hs
    rw [hy,terminalValue,abs_div,abs_of_pos a.i.variance_pos,div_le_iff₀ a.i.variance_pos] at hs
    have hz := (abs_sub_abs_le_abs_sub _ _).trans hx
    have hu : |heightAt a P (b.r.firstFace (a.r.logPoint a.r.k)) (a.r.logPoint a.r.k)|
        ≤ (7/8*(2*R))*a.i.variance := by
      linarith only [hs,hz,mul_le_mul_of_nonneg_right hr a.i.variance_pos.le,a.i.variance_pos]
    rw [← div_le_iff₀ a.i.variance_pos,← abs_of_pos a.i.variance_pos,← abs_div] at hu
    rw [Cap.clip,min_eq_right (by linarith only [(abs_le.mp hu).2,hr]),
      max_eq_right (by linarith only [(abs_le.mp hu).1,hr])]
    exact hu
  rw [← h.shared_height hij,← h.cutoff] at hh
  exact (not_lt.mpr hh ((hb _ hij.le _ he).trans
    (mul_lt_mul_of_pos_right (by linarith only [hr]) a.i.variance_pos))).elim

end Critical.Shield.Method.Vary
