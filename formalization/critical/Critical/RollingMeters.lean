import Critical.RollingPrice

/-! The local mean measuring instrument is fixed ahead of the
choice of initial mass, with a radius common to the entire stage. -/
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

variable {F : ℕ → ℝ × State × State → ℝ}

def Gauge.view (g : Gauge W φ m B A) (y : ℝ) (w : ℝ × State × State) : ℝ :=
  g.meter (-w.1) w.2.1 y

def Meters (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (p : StripChain State (-L) (-N)) (F : ℕ → ℝ × State × State → ℝ) :=
  ∀ j < p.n, ∃ g : Gauge W φ m B (-p.time (j+1)), F j = g.view (-β*L)

theorem at_stop (hj : j < p.n) : N ≤ -p.time (j+1) := by
  have hh := (p.order (show j+1 ≤ p.n from hj)).trans_eq p.stop
  linarith only [hh]

theorem Tube.meters (h : Tube W φ m B J R N) (p : StripChain State (-L) (-N)) :
    ∃ F, Meters W φ m B p F := by
  classical
  refine ⟨fun j => if hj : j < p.n then
    (h.gauges _ (at_stop hj)).some.view (-β*L) else 0,?_⟩
  intro j hj
  exact ⟨_,dif_pos hj⟩

namespace Meters
variable (h : Meters W φ m B p F)
include h

theorem measure (e : Tube W φ m B J R N) (hf : r.Follows p)
    (hc : CrossingAt W φ m B J R N L r)
    (hj : j < p.n) (ht : t ∈ p.arc j)
    (hm : M = -t) (hv : CheckAt v (p.piece x j t) J R (-β*L) i) :
    ∃ l, Face (v.sample (p.piece x j t)) (-β*L) l ∧
      |v.read (p.piece x j t) l (-β*L) - p.seen x F j t| ≤ cost r N := by
  subst M
  obtain ⟨g,hg⟩ := h j hj
  have hh := e.arc (x := x) hf (le_refl (-β*L)) hj
  rw [StripChain.seen,hg]
  exact hc.measure v g (at_stop hj) (neg_le_neg ht.2) (StripChain.sizes hj ht).2
    (hh.upper ht) hv

theorem initial (e : Tube W φ m B J R N) (hf : r.Follows p)
    (hc : CrossingAt W φ m B J R N L r)
    (hx : CheckAt s x J R (-β*L) i) :
    ∃ l, Face (s.sample x) (-β*L) l ∧
      |s.read x l (-β*L) - p.seen x F 0 (p.time 0)| ≤ cost r N := by
  have ht := (p.left x 0).trans (p.initial x)
  have he : L = -p.time 0 := by rw [p.start,neg_neg]
  have hv : CheckAt s (p.piece x 0 (p.time 0)) J R (-β*L) i := by rwa [ht]
  have hm := h.measure e hf hc hf.1 (left_mem_Icc.mpr (p.le _)) he hv
  rwa [ht] at hm

end Meters

end Critical.Shield.Method.Vary
