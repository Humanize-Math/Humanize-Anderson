import PaperAlignment.VaryEndpointSelection
import Critical.LoopBatch

/-! Uniform choice of the whole mass selection, including the terminal
partial interval. The constants for the ODE may depend on the bound
for L times the incoming matrix defect. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}

variable {ι : Type*} {l : Filter ι} {u : ℝ} {d : ι → VaryEndpoint.Frame}
  (hw : VaryEndpoint.Window l u (fun n => (d n).i) (fun n => (d n).G))

include hw in
theorem last : Tendsto (fun n => (d n).i.last) l atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [hw.length.eventually (eventually_ge_atTop (2 * scale k)),
    hw.length.eventually (eventually_ge_atTop 1)] with n hn hi
  by_contra! h
  have he : scale (d n).i.last ≤ scale k := pow_le_pow_right₀ (by norm_num) h.le
  exact not_lt_of_ge hn (((d n).i.dyadic hi).2.trans_le (mul_le_mul_of_nonneg_left he
    (by norm_num)))

include hw in
theorem uniform (b : MassBox φ) (hb : 2*β ≤ 1) (hr : 40 ≤ b.B)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N)) (hj : b.M < J)
    (ha : 6*b.B ≤ A)
    (hs : ∀ᶠ n in l, ∃ t : Sweep W (d n).initial b, t.Measured m B J A ∧
        Crossing b.B t.F (b.ends (d n).i))
    (hctrl : ∀ᶠ k in atTop, Vary.Control W φ m 2 B J b.B A k) :
    ∃ C : ℝ, ∀ r : Rules, C ≤ r.K → r.c ≤ β/60 → (∀ᶠ N in atTop, r.Local N) →
      (∀ᶠ N in atTop, Estimates W φ m B J b.B A (|u|+1) N r) →
      ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (d n) b k,
        p.Control J A (|u|+1) r := by
  obtain ⟨C,hC⟩ := hw.size
  refine ⟨C,?_⟩
  intro r hK hc hlocal he
  have hD : r.K ≤ r.accumulated := r.basic.2.1.trans
    (loss_ge (r.basic.1.trans r.basic.2.1))
  obtain ⟨T,ht⟩ := eventually_atTop.mp he
  filter_upwards [Descent.produce r hlocal hg,hctrl,
    scale_tendsto.eventually (eventually_ge_atTop (30/β)),
    scale_tendsto.eventually (eventually_ge_atTop T)] with k hrun hrad hscale hk
  filter_upwards [hs,hw.length.eventually hg,hw.length.eventually (eventually_ge_atTop 1),
    (last hw).eventually (eventually_gt_atTop k),VaryEndpoint.Window.safe hw b q.beta hj,
    (VaryEndpoint.Window.deviation hw).abs.eventually
      (ge_mem_nhds (show |u| < |u|+1 by linarith)),hC]
    with n ⟨t,hm,hf⟩ h₀ hi hj' hv hu hm'
  obtain ⟨v,hv'⟩ := hrun (d n).i hi hj'
  refine ⟨⟨t,v⟩,hv',hm.begins h₀ hv,hm,hf,hi,hj',ha,hr,hb,hc,hscale,hu,?_,hrad,?_⟩
  · intro a b
    exact (hm' a b).trans (div_le_div_of_nonneg_right
      (by linarith only [hK,hD,r.positive]) (d n).i.length_pos.le)
  · intro j hj
    exact ht _ (hk.trans ((d n).i.stop_lower hi hj' hj))

variable {rates : Contact.Rates}
include hw in
theorem from_grid (b : MassBox φ) (hb : 2*β ≤ 1) (hr : 40 ≤ b.B)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (ha : 6*b.B ≤ rates.height φ β J)
    (hs : Spatial.Scarce W φ m B J (rates.height φ β J))
    (hin : ∀ᶠ n in l, ∃ t : Sweep W (d n).initial b, t.Measured m B J (rates.height φ β J) ∧
        Crossing b.B t.F (b.ends (d n).i))
    (hctrl : ∀ᶠ k in atTop, Vary.Control W φ m 2 B J b.B (rates.height φ β J) k) :
    ∃ K₀ : ℝ, ∀ r : Rules, K₀ ≤ r.K → r.δ ≤ 1/100 → r.c ≤ β/60 →
      (∀ᶠ N in atTop, r.Local N) →
      (∀ᶠ N in atTop, Gain W φ m B J b.B (rates.height φ β J) N r) →
      (∀ᶠ N in atTop, ObservesMean W φ m B J b.B N r) →
      (∀ᶠ N in atTop, LowerTests W φ m B J b.B N r) →
      ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (d n) b k,
        p.Control J (rates.height φ β J) (|u|+1) r := by
  obtain ⟨C,hC⟩ := uniform hw b hb hr hg hj ha hin hctrl
  obtain ⟨K₀,h₀⟩ := lower_tests (W := W) (m := m) (B := B) (J := J) (R := b.B)
    φ (by linarith only [hb])
  refine ⟨max K₀ C,?_⟩
  intro r hk hd hc hl hv ho hp
  apply hC r ((le_max_right _ _).trans hk) hc hl
  have hincoming : ∀ᶠ N in atTop, IncomingFacts W φ m B J b.B N := by
    apply Reset.incoming rates (by linarith only [hr]) ha hg _ hs.physical hs.fixed
    filter_upwards [hv] with N hn
    intro g x hx
    exact (hn.inward g le_rfl hx).reliable
  filter_upwards [prepare r (by linarith only [hd]) q.beta (by linarith only [hb]) (|u|+1),
    tube_eventually hg (b.pos.2.1.trans hj) b.pos.1 hm, hv,hincoming,ho,h₀,hp]
    with N hn ht hgain hi hmean h h'
  exact ⟨hn,ht,hgain,hi,hmean,h r ((le_max_left _ _).trans hk) hd h'⟩

end Critical.Shield.Method.Vary.MatrixStart
