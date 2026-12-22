import Critical.TransitGateTied
import Critical.TransitGateSync
import Critical.TransitGatePass
import Critical.RollingMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateStepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem actual (hn : N ≤ A) (hl : A ≤ M) (hu : M ≤ L) (hh : M ≤ (⌊A⌋₊:ℝ)+1)
    (g : Gauge W φ m.half B A) (v : Gauge W φ m.half B M)
    (hU : U ≤ 2*A) (hs : GateState W φ m B J R U M z)
    (hw : Margin (g.rolling M z) P (-β*N) R) :
    Through (v.sample z) P (-β*N) R ∧
    |v.meter M z (-β*N) - g.meter M z (-β*N)| ≤ V := by
  have hm := hn.trans hl
  have hy := h.early_time hu
  by_cases he : ⌊M⌋₊ = ⌊A⌋₊
  · obtain ⟨S,hd⟩ := h.inward hm hu hs.safe v
    have hf := g.from_rolling v z hl he hy hd hw
    obtain ⟨i,hi⟩ := h.at_meter hm hu hs.safe v
    rw [v.agree g hi hs.safe hl he,sub_self,abs_zero]
    exact ⟨hf,h.nonneg⟩
  have he' := floor_boundary hl hh v.pos.le he
  have h₀ : g.grid.logPoint 0 ≤ -β*U := half_start g h.short hU
  obtain ⟨S,hd⟩ := h.inward hm hu hs.safe v
  have hs' := switch_return h.switches hn he' hs.safe hy h.radius hd
    (fun _ hi _ ht h' => hs.early v _ hi _ ht (h'.trans h₀)) hw
  have h₁ : g.grid.logPoint 0 ≤ -β*N := half_start g h.short (by linarith only [hn,g.pos])
  exact ⟨hs',(switch_mean h.switches hn he' g v hs.safe hy h₁
    (by linarith only [h.radius]) hs').trans (h.change M hm)⟩

theorem step (hf : GateArc W φ m B J R N L V p j)
    (hs : ∀ t ∈ p.arc j, GateState W φ m B J R U (-t) (p.piece x j t))
    (hr : GateAt W φ m.half B R (-β*N) ζ E (-p.time (j+1)) (p.node x (j+1)))
    (he : V*N+E ≤ D') :
    ∀ t ∈ p.arc j, GateAt W φ m.half B R (-β*N) ζ (V*(N+1)+E)
      (-t) (p.piece x j t) := by
  have hN := (h.have_gauges N le_rfl).some.pos
  rcases (p.le j).eq_or_lt with heq|hl
  · intro t ht
    have hu := le_antisymm ht.2 (heq.ge.trans ht.1)
    subst t
    rw [p.right]
    exact fun v => ⟨(hr v).1, (hr v).2.trans
      (le_add_of_nonneg_left (mul_nonneg h.nonneg (by linarith only [hN])))⟩
  let g := (h.have_gauges _ (hf.bottom)).some
  have ht := h.rolling hf hl g (fun t ha => (hs t ha).safe) hr he
  have hd := h.data hf x
  have hv (t) (hu : t ∈ p.arc j) (v : Gauge W φ m.half B (-t)) :=
    h.actual (hf.bottom) (neg_le_neg hu.2) (hf.bounds hu).2 (hd.upper hu) g v hf.entry
      (hs t hu) (ht t hu)
  intro t hu v
  have hc := h.travel hf hl g (fun t ha => (hs t ha).safe) hu (by
    intro w hw
    have hh : w ∈ p.arc j := ⟨hu.1.trans hw.1,hw.2⟩
    exact ⟨_,(hv w hh (h.have_gauges _ (hf.bounds hh).1).some).1⟩)
  obtain ⟨hv',hh⟩ := hv _ hu v
  exact ⟨hv', (abs_sub_le _ (g.meter (-t) (p.piece x j t) (-β*N)) _).trans
    ((add_le_add hh ((abs_sub_le _ (g.meter (-p.time (j+1)) (p.node x (j+1)) (-β*N)) _).trans
      (add_le_add hc (hr g).2))).trans_eq (by ring))⟩

end GateRules
end Critical.Shield.Method.Vary

