import PaperAlignment.VaryEntrancePass
import PaperAlignment.VaryEndpointTuned

/-! The two non-dyadic steps give an exponentially accurate dyadic
replacement, with the bare matrix and clock estimated simultaneously.
No cap assumption is used after the second step. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntranceCoarseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {C α U : ℝ} {j : ℕ}
namespace Walk

theorem Control.first_record {p : Walk W m B f b k}
    (h : p.Control J A H r)
    (hj : j+1 = f.i.last) {z : ℝ}
    (hz : z ∈ points (b.ends f.i))
    (hf : ∀ l ≤ 1, |(p.plan A).F l z| ≤ b.B)
    (hi : Inside f.i.length (f.body z))
    (hs : 1 ≤ Critical.scale j) (hc : 0 ≤ C)
    (hr : ∀ N ∈ Icc (Critical.scale j) (2*Critical.scale j), LawRays W φ m B J b.B N (Critical.scale j) C α r)
    (ht : ∀ {U V : Law}, RealAxis.Resets φ (Seed.copy W 0) U V (Critical.scale j) (C+33*r.K) α →
      RealAxis.PhysicalMesh φ (Seed.copy W 0) U V ((C+33*r.K)*Real.exp (-α*Critical.scale j))) :
    ∃ w : Record.Box,
      Tuned r (atOrigin f) (Critical.scale j) (w.point j 2 (by norm_num)) ∧
      dist (lawHomeo.symm (f.law φ W z)) (coarse φ W j w) ≤
        (C+33*r.K)*Real.exp (-α*Critical.scale j) := by
  have hk := h.last
  have hn : f.i.last-j < f.i.last+1-k := by omega
  have hj' : j < f.i.last := by omega
  have hstem : ∀ l ≤ f.i.last-j, p.Stem J A r l z :=
    fun l hl => h.stem (hl.trans hn.le) hz (fun i hi => hf i (by omega))
  obtain ⟨hb,hx,_⟩ := h.land hn (hstem _ le_rfl)
  have he := Batch.dyadic_index hj'
  rw [he] at hb hx
  have htune := record_tuned (scale_pos j) hb hx.toInside
  obtain ⟨w,hw,_⟩ := Record.Box.represent (j := j) (by norm_num : (0:ℝ) ≤ 2)
    (record (scale_pos j) (p.state (f.i.last-j+1) z)) 0 (by norm_num : |(0:ℝ)| ≤ 0)
  have hv : coarse φ W j w = lawHomeo.symm (p.vertex z j) := by
    rw [vertex,if_pos hj',Batch.dyadic_index hj',stateLaw,dif_pos (scale_pos j),
      copied_law,coarse,hw]
  refine ⟨w,hw.symm ▸ htune,?_⟩
  rw [hv,← terminal (p:=p),← hj,dist_comm]
  exact (ht (h.reset (by omega) hj' hi hstem hs hc hr)).mesh.bound

end Walk
end Critical.Shield.Method.Vary.MatrixStart
