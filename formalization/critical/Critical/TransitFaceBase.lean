import Critical.TransitGateInitial
import Critical.TransitFaceBox

/-! In the half-speed gauge a single continuous function of the
starting mass has controlled values at both ends of a returning segment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitFaceBaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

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




variable {rates : Contact.Rates} {u : ℝ}


open Critical.Shooting
variable {c : ℝ}

theorem face_base (hh : GateWindow W φ m B J (2*b.B) (scale i.last))
    (hlarge : 100 < 2*b.B) (hi : 1 ≤ i.length)
    (g : Gauge W φ m.half B i.length)
    (hs : ∀ t ∈ points (b.ends i), Trajectory.Body.Safe (d.s.β/2) J i.length (Trajectory.Body.entry i t))
    (hf : FaceBox W φ m B (4*(2*b.B)) b i)
    (hc : c ∈ points (b.ends i)) (hx : x ∈ points (b.ends i))
    (hn : 0 < (⌊i.length⌋₊:ℝ)) (w : Mesh s.setup (scale i.last) (micro (2+1) B i))
    (he : ∀ j ≤ w.k, ∀ t ∈ w.arc j,
      |heightAt (entrance W φ m B i hn w c) P j t| ≤ (3/2)*b.B*i.variance)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hact : ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ + 1) rates
      (record i.length_pos (Trajectory.Body.entry i x))) :
    ∃ F : ℝ → ℝ, ContinuousOn F (points (b.ends i)) ∧
      (∀ t ∈ points (b.ends i), CutSignal (g.sample (Trajectory.Body.entry i t)) P
        (2*b.B) (-d.s.β*scale i.last) (F t)) ∧
      |F c| ≤ 7/8*(2*b.B) ∧ |F x| ≤ 7/8*(2*b.B) := by
  obtain ⟨hl,hu⟩ := i.dyadic hi
  obtain ⟨F,hF,hcut⟩ := hh.signals hlarge hl hu.le g ⟨c,hc⟩
    (Trajectory.Body.entry_cont i).continuousOn hs
  have hr : 0 < 2*b.B := by linarith only [hlarge]
  refine ⟨F,hF,hcut,?_,?_⟩
  · have hb : BeforeCap P (4*(2*b.B)) (entrance W φ m B i hn w c) := by
      intro j hj _ t ht
      exact (he _ hj.le t ht).trans_lt (mul_lt_mul_of_pos_right
        (by linarith only [hr]) i.variance_pos)
    have ho := (hf hn w c hc hb).1
    have hm := gate_entry (u := w) (hn := hn) g (hs c hc).toInside hu.le
    refine hm.signal_bound (Half.steps ho) (final_radius _) hr (hcut c hc) ?_
    intro j hj t ht
    exact (he j hj t ht).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hr]) i.variance_pos.le)
  apply (hcut x hx).within hr
  intro j hj t ht ht'
  have ha := hh.at_first hl hu.le g (hs x hx)
  exact (g.scanned_at hu hact j (hj.trans ha.bound) t ht ht').le.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hsize.2,hr])
      (g.sample (Trajectory.Body.entry i x)).i.variance_pos.le)

end Batch
end Critical.Shield.Method.Vary
