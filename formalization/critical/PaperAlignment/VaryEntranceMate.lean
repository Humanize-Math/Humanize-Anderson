import PaperAlignment.VaryEntranceTip
import Critical.TransitGateGuard

/-! The two physical meshes have the same screened matrix even at
a non-scalar terminal frame. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntranceMateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Batch
variable {M c ζ T : ℝ} {hn : 0 < (⌊f.i.length⌋₊:ℝ)}
  {w : Mesh q.setup M (micro (2+1) B f.i)}

def firstSample (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {M : ℝ} (f : VaryEndpoint.Frame) (hn : 0 < (⌊f.i.length⌋₊:ℝ))
    (w : Mesh q.setup M (micro (2+1) B f.i)) (c : ℝ) :=
  Alarm.physical W φ m (2+1) B M f.i c (f.i.y*Real.sqrt f.G.det/f.i.length-1)
    f.cube hn w

private theorem mate_points {L : ℝ} (p' : Record.Point L 2)
    (r' : Mesh q.half.setup L (micro (2+1) B p'.i))
    (h' : Start φ (Seed.copy W 0) q.half.setup (2+1) B L p'.i)
    (hi : p'.i = f.i) (hg : p'.G = f.G) (hl : L ≤ 2*M) :
    GateMate (firstSample W φ m B f hn w c) (course W φ q.half m.half p' r' h' c) := by
  rcases f with ⟨i,G,hs,hG,hb⟩
  change p'.i = i at hi
  change p'.G = G at hg
  subst i
  subst G
  exact gate_mate W φ m c (p'.i.y*Real.sqrt p'.G.det/p'.i.length-1) hG hn w r' hl

theorem first_mate (g : Gauge W φ m.half B f.i.length)
    (hx : Trajectory.Body.Inside f.i.length (f.body c))
    (hl : f.i.length ≤ 2*M) :
    GateMate (firstSample W φ m B f hn w c) (g.sample (f.body c)) := by
  obtain ⟨hc,_,hG⟩ := values g.pos _ hx
  rw [Gauge.sample,hc]
  exact mate_points _ _ _ (f.cut hx) (hG.trans (f.body_matrix c)) hl

theorem first_height (hi : 1 ≤ f.i.length) (hM : f.i.stopLength 1 ≤ M)
    (hT : 4*(3/2*R) < T)
    (h : GateWindow W φ m B J R (f.i.stopLength 1))
    (ht : GateTip W φ m B J R (f.i.stopLength 1) f.i.length (f.body c) ζ)
    (hd : GateFace W φ m B T (firstSample W φ m B f hn w c)) :
    let a := firstSample W φ m B f hn w c
    (∀ j ≤ w.k, ∀ t ∈ w.arc j, |heightAt a P j t| ≤ (3/2*R)*f.i.variance) ∧
    (GateLinks W φ m B f.i.length → M = f.i.stopLength 1 → |ζ-m.terminalRead P a| ≤ 1/4) := by
  intro a
  obtain ⟨hl,hu,_⟩ := gate_clock hi
  obtain ⟨g⟩ := h.have_gauges _ hl
  have ha : GateMate a (g.sample (f.body c)) :=
    first_mate g ht.safe.toInside (hu.trans (by linarith only [hM]))
  have hf : a.r.logPoint a.r.k = -β*M := final_radius a
  have hp := ht.finish h hi hl hT g ha (hf.le.trans (mul_le_mul_of_nonpos_left hM
    (neg_nonpos.mpr q.beta.le))) hd
  refine ⟨hp.1,fun hs he => hp.2 hs ?_⟩
  rw [hf,he]

end Critical.Shield.Method.Vary.MatrixStart
