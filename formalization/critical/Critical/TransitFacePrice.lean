import Critical.TransitGateFinish
import Critical.TransitFaceRaw

/-! A retained signal supplies both the prefix bound on every
compatible shorter mesh and a normalized physical mean comparison. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFacePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace GateWindow
variable (h : GateWindow W φ m B J R N)
include h

theorem signal_prefix (hL : N ≤ L) (hl : L ≤ 2*N)
    (g : Gauge W φ m.half B L) (hx : Trajectory.Body.Safe (β/2) J L x)
    (hs : CutSignal (g.sample x) P R (-β*N) u) (hu : |u| ≤ R)
    (ha : GateMate a (g.sample x)) (ht : a.r.logPoint a.r.k ≤ -β*N) :
    BeforeCap P (4*R) a := by
  obtain ⟨_,hi⟩ := h.inward hL hx g
  have hh := hs.keep hi (h.at_first hL hl g hx) hu
  intro j hj _ t hm
  exact (ha.bounds ht hh.2.2 _ hj _ hm).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [h.radius]) a.i.variance_pos)

theorem signal_price (hL : N ≤ L) (hl : L ≤ 2*N)
    (g : Gauge W φ m.half B L) (hx : Trajectory.Body.Safe (β/2) J L x)
    (hs : CutSignal (g.sample x) P R (-β*N) u) (hu : |u| ≤ R)
    (ha : GateMate a (g.sample x)) (ht : a.r.logPoint a.r.k = -β*N)
    (hf : GateFace W φ m B (4*R) a) (hk : GateLinks W φ m B L) :
    |u - Real.exp (-β*N)^2 * m.terminalRead P a / a.i.variance| ≤ R/24 := by
  have hc := h.signal_prefix hL hl g hx hs hu ha ht.le
  obtain ⟨ho,hp,_⟩ := hf hc
  have he := hk.compare g hx ha ho ht hp
  obtain ⟨_,hi⟩ := h.inward hL hx g
  have hy := h.at_first hL hl g hx
  obtain ⟨hd,h₁,_⟩ := hs.keep hi hy hu
  have h₂ := h.scalm hL hx g hd hy
  rw [← (g.meter_read g hx hy le_rfl rfl).2] at h₂
  have hv := (g.sample x).i.variance_pos
  have h₃ : |Real.exp (-β*N)^2*g.meter L x (-β*N) -
      Real.exp (-β*N)^2*m.terminalRead P a| ≤ (g.sample x).i.variance := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (he.trans (by norm_num))).trans
      (h.charge g.pos hl (h.clock hL hx g))
  rw [h₁,ha.cutoff,← sub_div,abs_div,abs_of_pos hv,div_le_iff₀ hv]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ h₃).trans
    (by linarith only [mul_le_mul_of_nonneg_right h.radius hv.le,hv]))

end GateWindow

theorem GateMate.signal_bound {b : Course (Space Ω) m.half} (h : GateMate a b)
    (hk : 0 < a.r.k) (ht : a.r.logPoint a.r.k = y) (hr : 0 < R)
    (hu : CutSignal b P R y u)
    (hb : ∀ i ≤ a.r.k, ∀ t ∈ a.r.arc i,
      |heightAt a P i t| ≤ (7/8*R)*a.i.variance) :
    |u| ≤ 7/8*R := by
  subst y
  obtain ⟨hi,hf,hg⟩ := h.first hk
  apply hu.within hr
  intro l hl t hm hm'
  have hj := hl.trans_lt hi
  rw [← h.shared_height hj,← h.cutoff]
  refine hb l hj.le t ⟨(h.shared _ hj).2.2.1.le.trans hm.1,?_⟩
  rcases hl.eq_or_lt with he|hl
  · rw [he]
    exact hm'.trans hf.inside.2
  rw [(h.shared _ (lt_of_le_of_lt hl hi)).2.2.1]
  exact hm.2

end Critical.Shield.Method.Vary
