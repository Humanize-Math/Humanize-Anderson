import Critical.TransitGateBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {ζ V w₀ : ℝ}

/-- The target uses the actual variance at the new length, even when
the displacement parameter is nonzero. -/
def GateTarget (β N R ζ : ℝ) : Prop :=
  ∃ w₀ : ℝ, 0 < w₀ ∧ |2*Real.pi^2/w₀-N| ≤ N/8 ∧
    |Real.exp (-β*N)^2 * ζ| ≤ (9/20*R)*w₀

structure GateWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop where
  short : 2*β ≤ 1
  radius : 80 ≤ R
  positive : 0 < N
  have_gauges : ∀ M ≥ N, Nonempty (Gauge W φ m.half B M)
  switches : Reset.IncomingFacts W φ m.half B J R N
  inward : ∀ {M : ℝ}, N ≤ M → ∀ {z : State},
    Trajectory.Body.Safe (β/2) J M z → ∀ v : Gauge W φ m.half B M,
      ∃ S, Inward (v.sample z) P R S
  clock : ∀ {M : ℝ}, N ≤ M → ∀ {z : State},
    Trajectory.Body.Safe (β/2) J M z → ∀ v : Gauge W φ m.half B M,
      |2*Real.pi^2/(v.sample z).i.variance-M| ≤ M/8
  charge : ∀ {M w : ℝ}, 0 < M → M ≤ 2*N →
    |2*Real.pi^2/w-M| ≤ M/8 → Real.exp (-β*N)^2 ≤ w
  scalm : ∀ {M : ℝ}, N ≤ M → ∀ {z : State},
    Trajectory.Body.Safe (β/2) J M z → ∀ v : Gauge W φ m.half B M,
    ∀ {j : ℕ}, Through (v.sample z) P (-β*N) R → Face (v.sample z) (-β*N) j →
    |heightAt (v.sample z) P j (-β*N) - Real.exp (-β*N)^2 * v.read z j (-β*N)| ≤
      R/60*(v.sample z).i.variance

/-- Radial control at every earlier point including both faces of
a simultaneous insertion. -/
theorem gate_radial (h : Inward a P R A) (hs : Through a P y R) (hj : Face a y j)
    (hy : |heightAt a P j y| ≤ (7/5*R)*a.i.variance)
    (i : ℕ) (hi : i ≤ a.r.k) (t : ℝ) (ht : t ∈ a.r.arc i) (hle : t ≤ y) :
    |heightAt a P i t| ≤ (29/20*R)*a.i.variance := by
  have hv := a.i.variance_pos
  have hp := h.large
  rcases le_or_gt i j with hij|hji
  · obtain ⟨r⟩ := h.radial y hs j hj i hij t ht hle
    rw [← div_le_iff₀ hv,← show |heightAt a P i t/a.i.variance| =
      |heightAt a P i t|/a.i.variance by rw [abs_div,abs_of_pos hv]]
    rw [← div_le_iff₀ hv,← show |heightAt a P j y/a.i.variance| =
      |heightAt a P j y|/a.i.variance by rw [abs_div,abs_of_pos hv]] at hy
    by_contra! hbad
    have hc : 0 ≤ |heightAt a P i t/a.i.variance|-r.A/2-r.J := by
      linarith only [hbad,hp,r.spare]
    linarith only [hy,hbad,hp,r.spare,r.run.growth,
      mul_le_mul_of_nonneg_right r.run.one_le hc]
  have he := le_antisymm hle (hj.inside.2.trans ((a.r.logPoint_mono hji).trans ht.1))
  subst t
  have hh := h.reliable.shift hs (by linarith) h.gap ⟨hi,ht⟩ hj
  linarith only [hh,hy,abs_sub_abs_le_abs_sub (heightAt a P i y) (heightAt a P j y),
    mul_le_mul_of_nonneg_right hp hv.le,hv]

private theorem gate_small {w d u ν : ℝ} (hr : 80 ≤ R) (hw : 0 < w)
    (he : w₀ ≤ 3*w) (hh : d^2 ≤ w)
    (ht : |d^2 * ζ| ≤ (9/20*R)*w₀) (hν : |ν - ζ| ≤ 1)
    (hu : |u - d^2 * ν| ≤ R/60*w) : |u| ≤ (7/5*R)*w := by
  have hc : |d^2 * ν - d^2 * ζ| ≤ w := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) hν).trans hh
  linarith only [abs_sub_abs_le_abs_sub u (d^2*ν),hu,
    abs_sub_abs_le_abs_sub (d^2*ν) (d^2*ζ),hc,ht,hw,
    mul_le_mul_of_nonneg_right hr hw.le,
    mul_le_mul_of_nonneg_left he (by linarith only [hr] : 0 ≤ R)]

namespace GateWindow
variable (h : GateWindow W φ m B J R N)
include h

theorem small (hT : GateTarget β N R ζ) (hm : N ≤ M) (hM : M ≤ 2*N)
    (hx : Trajectory.Body.Safe (β/2) J M z) (v : Gauge W φ m.half B M)
    (ht : Through (v.sample z) P (-β*N) R) (hd : |v.meter M z (-β*N)-ζ| ≤ 1) :
    ∀ i ≤ (v.sample z).r.k, ∀ t ∈ (v.sample z).r.arc i, t ≤ -β*N →
      |heightAt (v.sample z) P i t| ≤ (29/20*R)*(v.sample z).i.variance := by
  obtain ⟨w₀,h₀,hw₀,hu⟩ := hT
  obtain ⟨i,hi⟩ := v.face hx (by linarith only [h.short]) hM (by linarith only [hm])
  rw [show -(β/2)*(2*N) = -β*N by ring] at hi
  obtain ⟨hf,he⟩ := v.meter_read v hx hi le_rfl rfl
  rw [he] at hd
  have hw := (v.sample z).i.variance_pos
  have hc := h.clock hm hx v
  obtain ⟨S,hs⟩ := h.inward hm hx v
  exact gate_radial hs ht hf (gate_small h.radius hw
    (gate_variance hw h₀ hM h.positive.le hc hw₀)
    (h.charge v.pos hM hc) hu hd (h.scalm hm hx v ht hf))

theorem rules_closed (hT : GateTarget β N R ζ) (hl : L ≤ 2*N)
    (hr : GateRays W φ m B J R N r) (hb : GateBudget β N V r) :
    GateRules W φ m B J R N L ζ 1 V r := by
  refine ⟨h.short,h.radius,hl,h.have_gauges,h.switches,
    fun hm _ _ hx => h.inward hm hx,?_,hr,hb.1,hb.2.1⟩
  intro M hm hM z hx v ht hd i hi t hmem hle
  exact (h.small hT hm (hM.trans hl) hx v ht hd i hi t hmem hle).trans
    (mul_le_mul_of_nonneg_right (by linarith only [h.radius]) (v.sample z).i.variance_pos.le)

theorem rules (hT : GateTarget β N R ζ) (hl : L < 2*N)
    (hr : GateRays W φ m B J R N r) (hb : GateBudget β N V r) :
    GateRules W φ m B J R N L ζ 1 V r :=
  h.rules_closed hT hl.le hr hb

end GateWindow
end Critical.Shield.Method.Vary

