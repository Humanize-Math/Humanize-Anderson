import Critical.TransitGateTip

/-! Recover the stopped scalar on the ordinary gauge. The last jump
is estimated by the same two-face bound used on interior mesh ties. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateOutputInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem open_to_through {S : ℝ} (h : Inward a P R S) (hk : 0 < a.r.k)
    (hu : ∀ j < a.r.k, ∀ t ∈ a.r.arc j, |heightAt a P j t| ≤ (29/20*R)*a.i.variance) :
    priorSafe a P a.r.k ∧ Through a P (a.r.logPoint a.r.k) R := by
  have hp := h.reliable.2 _ le_rfl (fun j hj t ht => (hu j hj t ht).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [h.large,h.gap]) a.i.variance_pos))
  refine ⟨hp,?_⟩
  intro i hi y hy _
  rcases hi.eq_or_lt with he|hl
  · subst i
    rw [a.r.last_arc,mem_singleton_iff] at hy
    subst y
    let j := a.r.k-1
    have hj : j < a.r.k := Nat.sub_lt hk Nat.one_pos
    have ht := a.r.arc_right j
    rw [show j+1 = a.r.k from Nat.sub_add_cancel hk] at ht
    have hd := h.reliable.1 _ le_rfl hp j hj.le _ ht (a.r.arc_left _)
    have hh := (abs_sub_abs_le_abs_sub _ _).trans hd
    linarith only [hh,hu j hj _ ht,mul_le_mul_of_nonneg_right h.large a.i.variance_pos.le,
      a.i.variance_pos]
  exact (hu i hl y hy).trans (mul_le_mul_of_nonneg_right (by linarith only [h.large])
    a.i.variance_pos.le)

theorem GateWindow.output {ζ : ℝ} (h : GateWindow W φ m B J R N)
    (hn : GateLinks W φ m B N) (w : Gauge W φ m B N)
    (hw : w.Works J R) (ha : 6*R ≤ A)
    (hx : Trajectory.Body.Safe β J N x) (hx' : Trajectory.Body.Safe (β/2) J N x)
    (ht : |Real.exp (-β*N)^2 * ζ| ≤ (9/20*R)*(w.sample x).i.variance)
    (hu : GateAt W φ m.half B R (-β*N) ζ E N x) (he : E ≤ 1/8) :
    |reading (w.sample x) P R A| ≤ R := by
  let g := (h.have_gauges _ le_rfl).some
  have hv := (w.sample x).i.variance_pos
  have hc := hw.clock _ hx
  have ht' : GateTarget β N R ζ := ⟨_,hv,hc,ht⟩
  have hl : N ≤ 2*N := by linarith only [h.positive]
  obtain ⟨hp,hd⟩ := hu g
  have hb := (w.mate g x).bounds (w.terminal x).le
    (h.small ht' le_rfl hl hx' g hp (hd.trans (he.trans (by norm_num))))
  obtain ⟨S,hi⟩ := hw.inward _ hx
  obtain ⟨hs,ho⟩ := open_to_through hi (Half.steps (w.valid hx).origin) hb
  refine Gauge.stopped_same hw.pos ha ho ?_
  have hdiff := hn.reading w g hx hx' hs
  rw [abs_sub_comm] at hdiff
  have hd' : |w.mark x-ζ| ≤ 1 :=
    (abs_sub_le _ _ _).trans ((add_le_add hdiff hd).trans (by linarith only [he]))
  have hmul : |Real.exp (-β*N)^2*w.mark x - Real.exp (-β*N)^2*ζ| ≤
      (w.sample x).i.variance := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) hd').trans (h.charge w.pos hl hc)
  unfold terminalValue
  rw [w.terminal] at ho ⊢
  rw [abs_div,abs_of_pos hv,div_le_iff₀ hv]
  have hh := (abs_sub_abs_le_abs_sub _ _).trans (hw.scale _ hx ho)
  linarith only [hh,(abs_sub_abs_le_abs_sub _ _).trans hmul,ht,hv,
    mul_le_mul_of_nonneg_right h.radius hv.le]

end Critical.Shield.Method.Vary
