import Critical.TransitSplit
import Critical.StripPass

/-! Continuation of the three barriers to the split inside the
first strip. No matrix or clock bound at the split is assumed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitReachInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem PairTests.reach_at {U : ℕ → ℝ → Prop} {F : ℕ → ℝ × State × State → ℝ}
    {w : Gauge W φ m B N} {ξ H : ℝ}
    (h : PairTests s w x J R y u i p r U F)
    (hc : StripReady β H N r) (hf : r.Follows p)
    (hl : (4/3)*N ≤ L) (hl' : L ≤ 2*N) (he : |ξ| ≤ H)
    (hx : Balanced ξ r.accumulated r.δ L L x) (hg : Gain W φ m B J R A N r)
    (hj : j < p.n) (ht : t ∈ p.arc j) :
    Balanced ξ r.accumulated r.δ N (-t) (p.piece x j t) ∧
      Trajectory.Body.Safe β J (-t) (p.piece x j t) := by
  obtain ⟨ht',hb⟩ := h.close hc hf hl hl' he hx
  have hu := (ht'.gate hg (hf.2.1 x).count hl').reach hj ht
  obtain ⟨_,_,hp,_⟩ := ht'.within j hj t ht hu
  exact ⟨hb j hj t ht hu,hp.valid⟩

namespace Descent
open Critical.Shooting
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {H : ℝ} {k : ℕ}
    {p : Descent W φ m B i k}

theorem PairedTests.first_split (h : p.PairedTests t J A r)
    (hi : 1 ≤ i.length) (hk : k < i.last) (hf : p.Follows r)
    (he : |couplingClock i.y-i.length| ≤ H)
    (hc : StripReady β H (i.stopLength 1) r)
    (hg : Gain W φ m B J b.B A (i.stopLength 1) r)
    (ht : Begins t m B J) {a : ℝ} (ha : a ∈ points (b.ends i)) (hx : |t.F a| ≤ b.B) :
    Balanced (couplingClock i.y-i.length) r.accumulated r.δ (i.stopLength 1)
      (scale i.last) (p.upperState hi hk a) ∧
      Trajectory.Body.Safe β J (scale i.last) (p.upperState hi hk a) := by
  have hn : 0 < i.last+1-k := by omega
  have hh : Arrived t p.observations A 0 {a} :=
    arrived_zero (singleton_subset_iff.mpr ha) (fun z hz => by rwa [mem_singleton_iff.mp hz])
  obtain ⟨s,hs⟩ := ht
  have hb := entry_balanced i a r.positive r.power
  obtain ⟨U,F,ht'⟩ := h 0 hn a hh hb s (hs a ha hx)
  obtain ⟨hl,hu⟩ := i.stop_separation hi (Nat.zero_le _)
  have hd := p.cut_valid hi hk
  have h₀ := ht'.reach_at hc (hf 0 hn) hl hu he hb hg hd.1 hd.2
  rw [neg_neg] at h₀
  exact h₀

end Descent
end Critical.Shield.Method.Vary
