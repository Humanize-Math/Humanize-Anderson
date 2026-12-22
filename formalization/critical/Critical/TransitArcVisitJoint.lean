import Critical.FixedTrackSequential
import Critical.TransitArcVisitAllowed

/-! A single smooth Fourier-valued function contains every fixed-screen readout.
The scale changes only frozen coordinates of its argument. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal Topology InnerProductSpace
local instance arcVisitJointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000



namespace FixedTrack
open Screen
open Alarm.Mass



private theorem visit_inverse {T : Operator} (h : IsUnit T) : ContDiffAt ℝ 1 Ring.inverse T := by
  obtain ⟨u,rfl⟩ := h
  exact contDiffAt_ringInverse ℝ u

private theorem visit_first (p : InputSpace) : ContDiffAt ℝ 1 first p := by
  have hw : ContDiffAt ℝ 1 (fun t : InputSpace => t.1) p := contDiffAt_fst
  have hv : ContDiffAt ℝ 1 (fun t : InputSpace => t.2) p := contDiffAt_snd
  exact hw.fst.add ((hw.snd.snd.add hv.fst).mul (contDiffAt_const (c:=free.G)))


open LinearFlow
abbrev VisitData := Triple × (Extras × ℝ)

def visitRead (k : Grid 4) (p : VisitData) :=
  Meter.diagonal (torusOperatorMode 1 k) p.2.2 (greenValue (p.1,p.2.1))

def visitSettings (k : Grid 4) (y : ℝ) :=
  (extras (-y) 0,Meter.refSum (time (-y)) 0 k)

theorem visit_cont (k : Grid 4) {y : ℕ → ℝ} {a : ℝ}
    (hy : Tendsto y atTop (𝓝 a)) :
    Tendsto (fun n => visitSettings k (y n)) atTop (𝓝 (visitSettings k a)) := by
  have ht : Tendsto (fun n => time (-y n)) atTop (𝓝 (time (-a))) := by
    simpa only [time,neg_neg] using hy.rexp.pow 2
  have hu : ‖(0:Coordinates.Kinetic)‖ ≤ 1/8 := by norm_num
  have hc : Real.exp (time (-a)*Meter.refSymbol 0 k)-1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (time_pos _) (Meter.refSymbol_pos hu _)))).ne'
  exact (extras_cont hy.neg tendsto_const_nhds).prodMk_nhds
    (tendsto_const_nhds.add (tendsto_const_nhds.div
      ((ht.mul tendsto_const_nhds).rexp.sub tendsto_const_nhds) hc))

theorem visit_smooth {Y : Type} [MeasurableSpace Y] {β : ℝ} (d : Contact Y β) (z : Y)
    (ha : Screen.Near d.a β) (hd : β ≤ 1) (k : Grid 4) :
    ContDiffAt ℝ 1 (visitRead k) (triple d z,visitSettings k (-d.s)) := by
  let p : VisitData := (triple d z,visitSettings k (-d.s))
  let e : VisitData → InputSpace := fun q => (q.1,q.2.1)
  have he : ContDiffAt ℝ 1 e p := contDiffAt_fst.prodMk contDiffAt_snd.fst
  have hi : IsUnit (first (e p)) := by
    change IsUnit (terminalFactor (- -d.s) (triple d z))
    rw [neg_neg]
    exact (terminal_spec d z ha hd).1
  have hg : ContDiffAt ℝ 1 greenValue (e p) :=
    (contDiffAt_const (c:=free.G)).mul ((visit_inverse hi).comp _ (visit_first _))
  have hr : ContDiffAt ℝ 1 (fun t : VisitData => t.2.2) p := contDiffAt_snd.snd
  exact ((hr.pow 2).mul ((Annular.entry (torusOperatorMode 1 k)).contDiff.contDiffAt.comp _
    (hg.comp p he))).sub hr

theorem visit_chord {θ y : ℕ → ℝ} {x u : ℕ → Triple} {p v : Triple} {a : ℝ}
    (h : Chord θ x u p v) (hy : Tendsto y atTop (𝓝 a)) {k : Grid 4}
    (hs : ContDiffAt ℝ 1 (visitRead k) (p,visitSettings k a)) :
    Chord θ (fun n => visitRead k (x n,visitSettings k (y n)))
      (fun n => visitRead k (u n,visitSettings k (y n)))
      (visitRead k (p,visitSettings k a))
      (fderiv ℝ (visitRead k) (p,visitSettings k a) (v,0)) := by
  have hf : Chord θ (fun n => visitSettings k (y n))
      (fun n => visitSettings k (y n)) (visitSettings k a) 0 :=
    ⟨h.ne,visit_cont k hy,visit_cont k hy,by simpa only [sub_self,smul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:Extras × ℝ)) atTop (𝓝 0))⟩
  exact (h.pair hf).map (hs.hasStrictFDerivAt le_rfl)

end FixedTrack
end Critical.Shield.Method.Vary.Lens
