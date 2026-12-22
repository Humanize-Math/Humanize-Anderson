import Critical.TransitGatePush

/-! Continuation on the fixed schedule of a single arc starting from
its left endpoint. Only the left endpoint can have a different floor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateForwardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {U : ℝ} {p : StripChain State (-U) (-K)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}


namespace GateRules
variable (h : GateRules W φ m B J R N L ζ D' V r)
include h

theorem advance (hf : GateArc W φ m B J R N L V p j) (ht' : p.time j < p.time (j+1))
    (g : Gauge W φ m.half B (-p.time (j+1)))
    (hs : ∀ t ∈ p.arc j, Trajectory.Body.Safe (β/2) J (-t) (p.piece x j t))
    (hr : GateAt W φ m.half B R (-β*N) ζ E (-p.time j) (p.node x j))
    (he : V*(N+1)+E ≤ D') :
    ∀ t ∈ Ioc (p.time j) (p.time (j+1)),
      GateAt W φ m.half B R (-β*N) ζ (V*(N+1)+E) (-t) (p.piece x j t) := by
  let d := h.data hf x
  have ha : p.time j ∈ p.arc j := left_mem_Icc.mpr ht'.le
  obtain ⟨hl,hh⟩ := hf.bounds ha
  let hv := (h.have_gauges _ hl).some
  have hb := hs _ ha
  rw [p.left] at hb
  have hn := (h.have_gauges N le_rfl).some.pos
  have he' : E ≤ D' := by
    linarith only [he,mul_nonneg h.nonneg (show 0 ≤ N+1 by linarith only [hn])]
  obtain ⟨hstart,hmove⟩ := h.enter (hf.bottom) (neg_lt_neg ht') hh (d.upper ha)
    g hv hb (hr hv).1 ((hr hv).2.trans he')
  have hleft : Through (g.rolling (-p.time j) (p.piece x j (p.time j))) P (-β*N) (19/20*R) := by
    rw [p.left]
    exact hstart
  let U := fun (t : ℝ) => Through (g.rolling (-t) (p.piece x j t)) P (-β*N) R
  have atRight (t) (ht : t ∈ Ioc (p.time j) (p.time (j+1)))
      (hu : ∀ u ∈ Icc (p.time j) t, U u) :
      GateAt W φ m.half B R (-β*N) ζ (V*(N+1)+E) (-t) (p.piece x j t) := by
    intro v
    have hsub := Ioc_subset_Icc_self ht
    obtain ⟨hl',hu'⟩ := hf.bounds hsub
    have hv' := hs _ hsub
    obtain ⟨i,hi⟩ := h.at_meter hl' hu' hv' v
    refine ⟨(g.through v _ (neg_le_neg ht.2) (d.floor_eq ht) (h.past_start hf ht.1)).mp
      (hu _ (right_mem_Icc.mpr ht.1.le)),?_⟩
    rw [v.agree g hi hv' (neg_le_neg ht.2) (d.floor_eq ht)]
    refine (abs_sub_le _ (g.meter (-p.time j) (p.node x j) (-β*N)) _).trans
      ((add_le_add (h.forward_cost hf ht' g hs hsub ?_)
        ((abs_sub_le _ (hv.meter (-p.time j) (p.node x j) (-β*N)) _).trans
          (add_le_add hmove (hr hv).2))).trans_eq (by ring))
    intro u hmem
    rcases hmem.1.eq_or_lt with rfl|hgt
    · rw [p.left]
      exact ⟨hv,(hr hv).1⟩
    have hem : u ∈ Ioc (p.time j) (p.time (j+1)) := ⟨hgt,hmem.2.trans ht.2⟩
    obtain ⟨hm,_⟩ := hf.bounds (Ioc_subset_Icc_self hem)
    let w := (h.have_gauges _ hm).some
    exact ⟨w,(g.through w _ (neg_le_neg hem.2) (d.floor_eq hem) (h.past_start hf hem.1)).mp
      (hu _ hmem)⟩
  have hu : ∀ t ∈ p.arc j, U t := by
    refine Trajectory.extend_closed (p.le j)
      (g.rolling_closed (M := fun t => -t) continuousOn_id.neg d.cont
        (fun _ ht => neg_le_neg ht.2) (fun _ ht => d.upper ht) hs d.radius isClosed_Icc)
      ?_ ?_
    · intro i hi y hy hy'
      exact (hleft i hi y hy hy').trans
        (mul_le_mul_of_nonneg_right (by linarith only [h.radius]) (Cutoff.variance_pos _).le)
    intro t ht hU
    refine g.rolling_margin (M := fun t => -t) continuousOn_id.neg d.cont
      (fun _ ht => neg_le_neg ht.2) (fun _ ht => d.upper ht) hs d.radius ht ?_
    rcases ht.1.eq_or_lt with rfl|hgt
    · exact hleft
    obtain ⟨hm,hM⟩ := hf.bounds ht
    let w := (h.have_gauges _ hm).some
    have hw := atRight t ⟨hgt,ht.2⟩ hU w
    have hh' := h.improve hm hM (hs _ ht) w hw.1 (hw.2.trans he)
    exact spare_margin ((g.through_margin w _ (neg_le_neg ht.2) (d.floor_eq ⟨hgt,ht.2⟩)
      (h.past_start hf hgt)).mpr hh') d.radius
  exact fun t ht => atRight t ht fun u hu' => hu _ ⟨hu'.1,hu'.2.trans ht.2⟩

end GateRules
end Critical.Shield.Method.Vary
