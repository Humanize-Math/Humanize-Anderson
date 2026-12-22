import Critical.StripGain

/-! No assumption on radial comparisons at an intermediate point.
The physical measurements on the two grids are compared at a
single fixed radius, even if the current time precedes the final one. -/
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

structure Depart (s : Gauge W φ m B L) (x : State) (J R y u : ℝ) (i : ℕ) : Prop
    extends CheckAt s x J R y i where
  small : |u| ≤ R
  value : u = heightAt (s.sample x) P i y/(s.sample x).i.variance

variable {F : ℕ → ℝ × State × State → ℝ} {U : ℕ → ℝ → Prop} {l : ℕ}

def cost (r : Rules) (N : ℝ) := r.K*Real.exp (-r.c*N)

structure Monitor (s : Gauge W φ m B L) (x : State) (J R y u : ℝ) (i : ℕ)
    (p : StripChain State (-L) (-N)) (r : Rules)
    (U : ℕ → ℝ → Prop) (F : ℕ → ℝ × State × State → ℝ) : Prop where
  depart : Depart s x J R y u i
  initial : ∃ l, Face (s.sample x) y l ∧ |s.read x l y - p.seen x F 0 (p.time 0)| ≤ cost r N
  path : p.Along x U F (cost r N) (cost r N)

theorem Monitor.consequence (h : Monitor s x J R y u i p r U F)
    (hg : Gain W φ m B J R A N r) (hc : (p.n:ℝ) ≤ r.K*N^5) (hl : L ≤ 2*N)
    (hj : j < p.n) (ht : t ∈ p.arc j) (hu : p.Until U j t)
    (hm : M = -t) (hv : CheckAt v z J R y l)
    (he : |v.read z l y - p.seen x F j t| ≤ cost r N) :
    Margin (v.sample z) P y R ∧
      (y < (v.sample z).r.logPoint (v.sample z).r.k →
        Nonempty (Transfer (v.sample z) P R A u y)) := by
  subst M
  have hn : N ≤ -t := by
    have hh := ht.2.trans ((p.order (show j+1 ≤ p.n from hj)).trans_eq p.stop)
    linarith only [hh]
  have hm : -t ≤ L := by
    have hh := p.start.ge.trans ((p.order (Nat.zero_le _)).trans ht.1)
    linarith only [hh]
  have ha := hg.inward v hn hv.valid
  obtain ⟨l₀,h₀,he₀⟩ := h.initial
  obtain ⟨d,hd⟩ := hg.reset hn hm hl h.depart.toCheckAt hv h₀ he₀ hc
    (h.path.held hj ht hu rfl he) h.depart.value
  exact ⟨ha.held hv.cap hv.face h.depart.small d,fun hlast =>
    ha.reliable.transfer hv.cap ha.large ha.gap hlast hv.face _ d hd⟩

end Critical.Shield.Method.Vary
