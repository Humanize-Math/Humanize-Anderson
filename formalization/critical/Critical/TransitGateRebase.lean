import Critical.TransitGateScan

/-! Transfer the quarter-rate reading to the half-rate mesh at the common terminal face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gateRebaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Trajectory.Chart


theorem GateWindow.rebase (h : GateWindow W φ m B J R N)
    (h' : GateWindow W φ m.half B J R M)
    (he : M = 2*N)
    (hx : Trajectory.Body.Safe (β/2) J M x)
    (hx' : Trajectory.Body.Safe (β/2/2) J M x)
    (g : Gauge W φ m.half.half B M)
    (hζ : |Real.exp (-(β/2)*M)^2 * ζ| ≤ (9/20*R)*(g.sample x).i.variance)
    (hread : GateAt W φ m.half.half B R (-(β/2)*M) ζ E M x)
    (hE : E ≤ 1) :
    ∃ ξ, GateTarget β N R ξ ∧ GateAt W φ m.half B R (-β*N) ξ 0 M x := by
  have hm : N ≤ M := by linarith only [he,h.positive]
  have htime : -(β/2)*M = -β*N := by rw [he]; ring
  have hc := h'.clock le_rfl hx' g
  have hg := (g.sample x).i.variance_pos
  have ht : GateTarget (β/2) M R ζ := ⟨_,hg,hc,hζ⟩
  have hu : M ≤ 2*M := by linarith only [g.pos]
  have hs := h'.small ht le_rfl hu hx' g (hread g).1 ((hread g).2.trans hE)
  have hth (v : Gauge W φ m.half B M) : Through (v.sample x) P (-β*N) R := by
    obtain ⟨_,hi⟩ := h.inward hm hx v
    have hh := (v.mate g x).bounds (v.terminal x).le hs
    rw [← htime,← v.terminal]
    exact (open_to_through hi (Half.steps (v.valid hx).origin) hh).2
  let v := (h.have_gauges _ hm).some
  refine ⟨v.meter M x (-β*N),?_,?_⟩
  · refine ⟨2*(g.sample x).i.variance, by positivity,?_,?_⟩
    · rw [show 2*Real.pi^2/(2*(g.sample x).i.variance)-N =
        (2*Real.pi^2/(g.sample x).i.variance-M)/2 by rw [show N = M/2 by linarith only [he]]; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [he,hc]
    obtain ⟨S,hi⟩ := h.inward hm hx v
    have hd := v.mate g x
    obtain ⟨hj,h₁,h₂⟩ := hd.first (Half.steps (v.valid hx).origin)
    rw [v.terminal] at hj h₁ h₂
    have h₁' := h₁
    rw [htime] at h₁'
    obtain ⟨hfv,hev⟩ := v.meter_read v hx h₁' le_rfl rfl
    obtain ⟨hfg,heg⟩ := g.meter_read g hx' h₂ le_rfl rfl
    have hh := hi.reliable.shift (hth v) (by linarith only [h.radius]) hi.gap hfv h₁'
    have hv := h.scalm hm hx v (hth v) hfv
    have hw := h'.scalm le_rfl hx' g (hread g).1 hfg
    rw [← hev,hd.cutoff] at hv
    rw [← htime,hd.shared_height hj,hd.cutoff] at hh
    rw [← heg] at hw
    have hmul : |Real.exp (-(β/2)*M)^2 * g.meter M x (-(β/2)*M) -
        Real.exp (-(β/2)*M)^2 * ζ| ≤ (g.sample x).i.variance := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_right (sq_nonneg _) ((hread g).2.trans hE)).trans (h'.charge g.pos hu hc)
    rw [← htime] at hv ⊢
    rw [abs_sub_comm] at hv
    have h₃ := (abs_sub_abs_le_abs_sub _ _).trans hv
    have h₄ := (abs_sub_abs_le_abs_sub _ _).trans hh
    have h₅ := (abs_sub_abs_le_abs_sub _ _).trans hw
    have h₆ := (abs_sub_abs_le_abs_sub _ _).trans hmul
    linarith only [h₃,h₄,h₅,h₆,hζ,mul_le_mul_of_nonneg_right h.radius hg.le,hg]
  intro w
  refine ⟨hth w,?_⟩
  obtain ⟨hj,ht⟩ := w.face hx (by linarith only [h.short]) he.le (by linarith only [hm])
  rw [show -(β/2)*(2*N) = -β*N by ring] at ht
  rw [w.agree v ht hx le_rfl rfl,sub_self,abs_zero]

end Critical.Shield.Method.Vary
