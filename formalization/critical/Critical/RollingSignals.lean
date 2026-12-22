import Critical.RollingFollow
import Critical.RollingMean
import Critical.StripSignals

/-! On an actual solution the same integer-switch comparisons
supply continuation, the jumps of the measured path and its
agreement with the terminal reading. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Reset (IncomingFacts)
local notation "kept" => Kept W φ m B J R (-β*L) p x

theorem Tube.switch (e : Tube W φ m B J R N) (hf : r.Follows p)
    (h : IncomingFacts W φ m B J R N) (hr : 40 ≤ R)
    (hj : j < p.n) (ht : t ∈ p.arc j)
    (v : Gauge W φ m B (-t)) (hx : Trajectory.Body.Safe β J (-t) (p.piece x j t))
    (g : Gauge W φ m B (-p.time (j+1))) :
    Incoming g v (p.piece x j t) (-β*L) R := by
  intro hi hm
  have hh := e.arc (x := x) hf (le_refl (-β*L)) hj
  have he := floor_boundary (neg_le_neg ht.2) (hh.upper ht) v.pos.le hi
  exact switch_margin h (at_stop hj) he hx (mul_le_mul_of_nonpos_left
    (StripChain.sizes hj ht).2 (neg_nonpos.mpr q.beta.le)) hr hm

theorem ObservesMean.signals (o : ObservesMean W φ m B J R N r)
    (e : Tube W φ m B J R N) (hf : r.Follows p) (h : IncomingFacts W φ m B J R N)
    (hb : 2*β ≤ 1) (hl : L ≤ 2*N) (hr : 40 ≤ R) (hc : r.c ≤ β/60)
    (hx : Depart s x J R (-β*L) u i)
    (hp : ∀ j < p.n, ∀ t ∈ p.arc j, p.Until kept j t →
      Trajectory.Body.Safe β J (-t) (p.piece x j t) → p.Paired r x kept j t) :
    ∃ G, Signals s x J R u i p r G := by
  have hn := (e.gauges N le_rfl).some.pos
  have hj := crossing_at h hn hb hl hr hc
  obtain ⟨F,hF⟩ := e.meters p
  obtain ⟨G,hG,he⟩ := o.follow hF e hf hj hb hl hx.toCheckAt
  refine ⟨G,⟨⟨hx,?_,hG⟩,?_,hp,?_⟩⟩
  · rw [he 0 _ (left_mem_Icc.mpr (p.le _))]
    exact hF.initial e hf hj hx.toCheckAt
  · intro j hk t ht _ M hM v z hz hv
    have hh := StripChain.sizes hk ht
    rw [he _ _ ht]
    obtain ⟨l,hface⟩ := v.face hz hb (hM.trans_le hh.2)
      (by linarith only [hM,hl,hh.1] : L ≤ 2*M)
    exact hF.measure e hf hj hk ht hM (v := v) (i := l) ⟨hz,hv,hface⟩
  intro j hj t ht _ _ v l hv g
  exact e.switch hf h hr hj ht v hv.valid g

end Critical.Shield.Method.Vary
