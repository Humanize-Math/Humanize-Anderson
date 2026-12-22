import Critical.TransitArcEarly

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcPairedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

variable {p f A z} {γ : ℝ} {q : Plan γ} {e : Method q.setup}

theorem EarlyMeter.paired {ρ : ℝ}
    (h : p.EarlyMeter f A z e J u R T κ) (hγ : d.s.β ≤ γ) (hρ : ρ ≤ κ)
    (ht : Gauge.FastWindow W φ e B R T)
    (hA : 1 ≤ K) (h₁ : 0 < δ) (hu' : δ < 1)
    (hL : 0 < L) (hξ : 2*ξ+δ < 1/2) (hK : Ample (K/2)) (hP : L ≤ (K/2)/4)
    (hz : ZeroCosts W φ e B R T K δ L ξ) :
    p.PairedStrips f A z J u K δ ρ := by
  intro D hD
  have hw := ht.comparisons (κ := ρ) hA h₁ hu' hL hξ hK hP D
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    (hw.and ((hz D hD).and (scale_tendsto.eventually (eventually_ge_atTop (1:ℝ)))))
  filter_upwards [h D hD,eventually_ge_atTop j₀] with j hj hj₀
  refine ⟨_,hj,?_⟩
  intro i hi i' hi' x x' n hn hl hl' hv hv' w y h₁ h₂
  obtain ⟨hc,⟨g,g',hg,hg'⟩,hN⟩ := h₀ n (hj₀.trans hn)
  have he : d.s.β/2 ≤ γ/2 := by linarith only [hγ]
  have hw : RegularEdge d.s.β D n w :=
    ⟨⟨h₁.left,h₁.left,h₁.first,h₁.first⟩,⟨h₂.left,h₂.left,h₂.first,h₂.first⟩⟩
  have hy : RegularEdge d.s.β D n y :=
    ⟨⟨h₁.right,h₁.right,h₁.last,h₁.last⟩,⟨h₂.right,h₂.right,h₂.last,h₂.last⟩⟩
  have hm := extend_ends h₁ he
  have hm' := extend_ends h₂ he
  refine hc w y (extend_ends hm (by linarith only [q.beta])) hm' ?_
  exact ⟨g,g',hg _ _ hm,hg' _ _ hm',
    ((hi x n hn hl hv hw).fixed hN hA).weaken hA hρ g g',
    ((hi' x' n hn hl' hv' hy).fixed hN hA).weaken hA hρ g g'⟩

theorem EarlyTests.compare (h : p.EarlyTests f A z J u κ) (hk : 0 < κ) :
    p.InitialSweep f A z J u κ ∧ ∃ K δ, 1 ≤ K ∧ 0 < δ ∧
      p.PairedStrips f A z J u K δ κ ∧ p.PairedStrips f A z J u K δ (24*κ) := by
  obtain ⟨γ,q,e,R,T,K,δ,L,ξ,hγ,hK,hδ,hu,hL,hξ,ha,h₀,hw,hz,ht,hm⟩ := h
  exact ⟨ht.initial hγ hk hw hK hδ hu hL hξ ha h₀ hz,K,δ,hK,hδ,
    hm.paired hγ (by linarith only [hk]) hw hK hδ hu hL hξ ha h₀ hz,
    hm.paired hγ le_rfl hw hK hδ hu hL hξ ha h₀ hz⟩

end Batch
end Critical.Shield.Method.Vary
