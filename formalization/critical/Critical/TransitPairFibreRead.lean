import Critical.TransitPairBox
import Critical.TransitPairBridge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPairReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {rates : Contact.Rates}


variable {R c u : ℝ} {j : ℕ} {y : Record.Box}
  {g : Gauge W φ m.half B (scale (j+1))}

theorem PairBox.small
    (box : PairBox W φ m B J R j (y.point (j+1) 2 (by norm_num)))
    (hw : GateWindow W φ m B J (2*R) (scale j))
    (hr : 80 ≤ R) (hL : 1 ≤ scale j)
    (hx : Trajectory.Body.Safe (β/2) J (scale (j+1)) (massFibre (j+1) y c))
    (hs : CutSignal (g.sample (massFibre (j+1) y c)) P (2*R) (-β*scale j) u)
    (h : LiftPoint W φ m B R j (y.point (j+1) 2 (by norm_num)) c) :
    |u| ≤ 7/8*(2*R) := by
  obtain ⟨hb,hf⟩ := box.start c h
  obtain ⟨hc,hn,r,hs'⟩ := h
  have hl : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  have hm := g.fibre_mate (z:=y) hl hc (hn:=hn) (r:=r)
  have he := (congrArg Cutoff.length hm.cutoff).trans (g.at_length (massFibre (j+1) y c))
  refine hm.small_face ((hL.trans (scale_mono (Nat.le_succ j))).trans he.ge) ?_
    (final_radius _) hr hs (box.faces c hc hb hf hn r) hs' (hm.visible_at (g.valid hx))
  rw [he,hm.cutoff]
  exact hw.clock (scale_mono (Nat.le_succ _)) hx g

theorem pair_prefix (hw : GateWindow W φ m B J (2*R) (scale j))
    (hc : |c| ≤ 2*Real.exp (2*scale (j+1)))
    (hx : Trajectory.Body.Safe (β/2) J (scale (j+1)) (massFibre (j+1) y c))
    (hs : CutSignal (g.sample (massFibre (j+1) y c)) P (2*R) (-β*scale j) u)
    (hu : |u| ≤ 2*R) (l : ℕ) (hl : j ≤ l) :
    let w := y.point (j+1) 2 (by norm_num)
    Trajectory.Chart.RunsIn W φ (BeforeCap (m:=m) P (4*(2*R))) (2+1) B (scale l) w.i c
      (w.i.y*Real.sqrt w.G.det/scale (j+1)-1) (matrixCube_of_upper w.symm w.cube) := by
  intro w hn r
  have hm : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  have hd := hm.trans (mul_le_mul_of_nonneg_left (scale_mono hl) (by norm_num))
  apply hw.signal_prefix (scale_mono (Nat.le_succ _)) hm g hx hs hu
    (g.fibre_mate (z:=y) hd hc (hn:=hn) (r:=r))
  rw [final_radius]
  exact mul_le_mul_of_nonpos_left (scale_mono hl) (neg_nonpos.mpr q.beta.le)

end Critical.Shield.Method.Vary
