import PaperAlignment.VaryEndpointMeterCluster
import PaperAlignment.TraceAll
import Critical.RecordBand

/-! The initial gauge is evaluated at the genuine length of the
cutoff. Its last arc is a singleton. The same cap as on the later
dyadic records therefore controls every observation in that gauge. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance layerAllowedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}

theorem initial_allowed (m : Method q.setup) (r : Rules)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (B J H : ℝ) :
    ∀ᶠ N in atTop, ∀ {A T : ℝ} {k : ℕ} {f : VaryEndpoint.Frame} {b : MassBox φ}
      (p : Walk W m B f b k), p.Control J A H r → 5*b.B < T → N = f.i.length →
      ∀ z, (p.plan A).Safe z → ∃ p₀ : Record.Point f.i.length 2,
        Allowed W φ m B J T f.i.length p₀ ∧ p₀.law φ (Seed.copy W 0) = f.law φ W z := by
  filter_upwards [sample_allowed m r W φ B J H] with N ha
  intro A T k f b p hp hT hN z hz
  subst N
  obtain ⟨hb,g,hg⟩ := hp.stem (Nat.zero_le _) hz.1 (fun i hi => hz.2 i (hi.trans (Nat.zero_le _)))
  let a := g.sample (f.body z)
  have he : a.r.logPoint a.r.k = -β*f.i.length := by
    have hh : -β*f.i.length ∈ a.r.arc a.r.k := hg.face.inside
    rw [a.r.last_arc,mem_singleton_iff] at hh
    exact hh.symm
  have hh (i : ℕ) (hi : i ≤ a.r.k) (t : ℝ) (ht : t ∈ a.r.arc i) :
      |heightAt a P i t| < 5*(T/5)*a.i.variance := by
    have hle : t ≤ -β*f.i.length := by
      rw [← he]
      rcases hi.eq_or_lt with h|h
      · rw [h,a.r.last_arc,mem_singleton_iff] at ht
        exact ht.le
      exact ht.2.trans (a.r.logPoint_mono h)
    exact (hg.cap i hi t ht hle).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hT]) a.i.variance_pos)
  refine ⟨record f.i.length_pos (f.body z),?_,?_⟩
  · exact ha g (R:=T/5) (by linarith) hp.clock (by linarith only [hp.beta]) hb hg.valid hh
  rw [f.record_law _ _ hg.valid.toInside,VaryEndpoint.Frame.law,copied_law]
  rfl

theorem allowed_layers (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (β : ℝ) :
    ∀ᶠ B in atTop, ∀ {s : Plan β} (m : Method s.setup), m.ReadyBasis φ (2+1) B →
      ∀ {J A H : ℝ}, SurveyBounds W φ m (2+1) B (Half.Domain W φ m 2 B J A) H →
      ∀ᶠ N in atTop, ∀ p : Record.Point N 2, Allowed W φ m B J A N p →
        Nonempty (p.Layers φ (Seed.copy W 0) s.setup.C β) := by
  filter_upwards [paper_trtransfer W φ (β:=β) (K:=0) le_rfl (L:=2) (by norm_num),
    ready (β:=β) φ (Seed.copy W 0) (L:=2) (by norm_num)] with B hb hready'
  intro s m hbase J A H hsurvey
  obtain ⟨T,ht⟩ := hsurvey.uniform
  obtain ⟨S,hS⟩ := hready' s
  filter_upwards [hb m hbase,eventually_ge_atTop S,eventually_ge_atTop T] with N hn hS' hN
  intro p h
  have hg : matrixCube p.G (1/16) := by
    intro i j
    exact (h.1 i j).trans (by linarith only [s.small])
  have ha := (ht _ _ _ _ _ (hN.trans p.size.length.ge) h.2.2).1
  have hhi : p.i.length ≤ 2*N := by linarith only [p.i.length_pos,p.size.length]
  obtain ⟨r⟩ := (hS _ hS' p.i p.size.length.ge hhi p.size.strength).1.grid_exists
  obtain ⟨hready,hp,hx,z,_⟩ := hn p hg h.2.1 ha r
  exact ⟨z.physical hready.1 hready.2 hp (point_mass p.size.length p.mass) hx _
    (Seed.physical φ (Seed.copy W 0) p)⟩

end Critical.Shield.Method.Vary.MatrixStart
