import Critical.ClockTimePair
import Critical.StripSteadySample
import Critical.RollingFollow

/-! Local sufficient conditions for a scalar measurement on an
integer strip. The response to a change in the frozen kinetic
coordinates is charged separately from the face error. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalPieceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


variable {d : ℝ}

structure Instrument (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (d : ℝ) (Y : ∀ {M}, Gauge W φ m B M → State → ℕ → ℝ) where
  read : ∀ {A}, Gauge W φ m B A → Input → ℝ
  active : ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
    ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → Site W φ m B J R N L n w →
    w ∈ r.domain N n ∧ NearLip (read g) w ∧
      ∀ a ∈ (r.tests N n).good w, LocalRay (read g) w (direction a) (fieldCost r.K N r.c)
  compare : ∀ {n : ℕ} {L A M : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M)
    {x z : State}, N ≤ A → A ≤ M → M ≤ L → L ≤ 2*N →
    (n:ℝ) ≤ A → M ≤ (n:ℝ)+1 →
    dist (kinetic x) (kinetic z) ≤ (1/(n:ℝ)^4)/2 →
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
    ∀ i < (v.sample x).r.k, -N/100 ∈ (v.sample x).r.arc i →
      |Y v x i - read g (-M,x,z)| ≤ fieldCost r.K N r.c/2 +
        sensitivity r.K N r.δ d * ‖kinetic x - kinetic z‖

variable {Y : ∀ {M}, Gauge W φ m B M → State → ℕ → ℝ}

namespace Instrument
variable (h : Instrument W φ m B J R N r d Y)

def Uses (p : StripChain State (-L) (-N)) (F : ℕ → Input → ℝ) :=
  ∀ j < p.n, ∃ g : Gauge W φ m B (-p.time (j+1)), F j = h.read g

theorem choose (e : Tube W φ m B J R N) (p : StripChain State (-L) (-N)) :
    ∃ F, h.Uses p F := by
  classical
  refine ⟨fun j => if hj : j < p.n then h.read (e.gauges _ (at_stop hj)).some else 0,?_⟩
  intro j hj
  exact ⟨_,dif_pos hj⟩

theorem steady (hF : h.Uses p F) (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hb : 2*β ≤ 1) (hl : L ≤ 2*N) (hx : CheckAt s x J R (-β*L) i) :
    p.Steady x kept F (fieldCost r.K N r.c) := by
  intro j hj ht' t ht hu
  obtain ⟨n,hs,_,hw,hk⟩ := hf.2.2 _ hj
  obtain ⟨g,hg⟩ := hF _ hj
  have hh := Site.of_kept e hb hl hx hj ht hu hs (hk _ _ ht)
  obtain ⟨ha,hb',hc⟩ := h.active g (slot_index hs ht') (at_stop hj) (neg_le_neg ht.2) hh
  rw [hg]
  exact ⟨hb',hc _ (hw _ ha)⟩

theorem point (hF : h.Uses p F) (hf : r.Follows p) (hl : L ≤ 2*N)
    (hj : j < p.n) (ht : t ∈ p.arc j)
    (hm : M = -t) (hv : Trajectory.Body.Safe β J M (p.piece x j t))
    (hc : Through (v.sample (p.piece x j t)) P (-β*L) R)
    {l : ℕ} (hi : l < (v.sample (p.piece x j t)).r.k)
    (hi' : -N/100 ∈ (v.sample (p.piece x j t)).r.arc l) :
    |Y v (p.piece x j t) l - p.seen x F j t| ≤ fieldCost r.K N r.c/2 +
      sensitivity r.K N r.δ d * ‖kinetic (p.piece x j t) - kinetic (p.node x j)‖ := by
  subst M
  obtain ⟨n,hs,_,_,hk⟩ := hf.2.2 _ hj
  obtain ⟨g,hg⟩ := hF _ hj
  have he := h.compare (n:=n) g v (at_stop hj) (neg_le_neg ht.2)
    (StripChain.sizes hj ht).2 hl (by linarith only [hs.strip.2])
    (by linarith only [hs.strip.1,ht.1]) (hk x t ht) hv hc l hi hi'
  rw [neg_neg] at he
  rw [StripChain.seen,hg]
  exact he

end Instrument
end Critical.Shield.Method.Vary
