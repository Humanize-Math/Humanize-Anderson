import Critical.TransitGateRelay
import Critical.StripIncoming

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGatePassInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {U : ℝ} {p : StripChain State (-U) (-K)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}

namespace GateRules
variable (h : GateRules W φ m B J R N L ζ D' V r)
include h


/- The left face of a non-degenerate arc need not use the same
integer as points on the arc. We close the stricter cap there by
continuity, and handle change of mesh separately. -/
theorem rolling (hf : GateArc W φ m B J R N L V p j) (ht' : p.time j < p.time (j+1))
    (g : Gauge W φ m.half B (-p.time (j+1)))
    (hs : ∀ t ∈ p.arc j, Trajectory.Body.Safe (β/2) J (-t) (p.piece x j t))
    (hr : GateAt W φ m.half B R (-β*N) ζ E (-p.time (j+1)) (p.node x (j+1)))
    (he : V*N+E ≤ D') :
    ∀ t ∈ p.arc j, Margin (g.rolling (-t) (p.piece x j t)) P (-β*N) R := by
  let d := h.data hf x
  have hh (t) (ht : t ∈ Ioc (p.time j) (p.time (j+1)))
      (v : Gauge W φ m.half B (-t)) :
      Through (g.rolling (-t) (p.piece x j t)) P (-β*N) R →
        Through (v.sample (p.piece x j t)) P (-β*N) R :=
    (g.through v _ (neg_le_neg ht.2) (d.floor_eq ht)
      (h.past_start hf ht.1)).mp
  have hu (C : ℝ) (hc : 0 < C) :
      IsClosed {t ∈ p.arc j | Through (g.rolling (-t) (p.piece x j t)) P (-β*N) C} :=
    g.rolling_closed (M := fun t => -t) continuousOn_id.neg d.cont
      (fun _ ht => neg_le_neg ht.2) (fun _ ht => d.upper ht) hs hc isClosed_Icc
  have hot (t) (ht : t ∈ Ioc (p.time j) (p.time (j+1)))
      (hm : Through (g.rolling (-t) (p.piece x j t)) P (-β*N) (9/10*R)) :
      ∀ᶠ u in 𝓝[p.arc j] t,
        Through (g.rolling (-u) (p.piece x j u)) P (-β*N) R :=
    g.rolling_margin (M := fun t => -t) continuousOn_id.neg d.cont
      (fun _ hu => neg_le_neg hu.2) (fun _ hu => d.upper hu) hs d.radius
      (Ioc_subset_Icc_self ht) (spare_margin (Gauge.margin_through.mpr hm) d.radius)
  have hand : Through (g.rolling (-p.time (j+1)) (p.piece x j (p.time (j+1)))) P (-β*N) R := by
    rw [p.right]
    exact (g.through g _ le_rfl rfl
      (h.past_start hf ht')).mpr (hr g).1
  simp only [Gauge.margin_through]
  refine Trajectory.return_closed ht' (hu R d.radius)
    (hu (9/10*R) (by linarith only [d.radius])) hand ?_ hot
  intro t ht hb
  obtain ⟨hl,hh'⟩ := hf.bounds (Ioc_subset_Icc_self ht)
  let v := (h.have_gauges _ hl).some
  have ht₀ := hs t (Ioc_subset_Icc_self ht)
  obtain ⟨i,hi⟩ := h.at_meter hl hh' ht₀ v
  have hc := hh t ht v (hb t (left_mem_Icc.mpr ht.2))
  have hm := v.agree g hi ht₀ (neg_le_neg ht.2) (d.floor_eq ht)
  have he' : |v.meter (-t) (p.piece x j t) (-β*N)-ζ| ≤ D' := by
    rw [hm]
    apply (abs_sub_le _ (g.meter (-p.time (j+1)) (p.node x (j+1)) (-β*N)) _).trans
    refine (add_le_add (h.travel hf ht' g hs (Ioc_subset_Icc_self ht) ?_) (hr g).2).trans he
    intro u hu
    have hu' := ht.1.trans_le hu.1
    have hn := hf.bounds (Ioc_subset_Icc_self (show u ∈ Ioc _ _ from ⟨hu',hu.2⟩))
    exact ⟨_,hh _ ⟨hu',hu.2⟩ (h.have_gauges _ hn.1).some (hb _ hu)⟩
  rw [← Gauge.margin_through]
  exact (g.through_margin v _ (neg_le_neg ht.2) (d.floor_eq ht) (h.past_start hf ht.1)).mpr
    (h.improve hl hh' ht₀ v hc he')

end GateRules
end Critical.Shield.Method.Vary

