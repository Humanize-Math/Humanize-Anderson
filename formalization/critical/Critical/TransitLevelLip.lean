import Critical.TransitLevelRoute
import Critical.FastGauge
import Critical.MeterSites
import Critical.AlarmBridgeFast

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}

namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}

def levelMeter (g : Gauge W φ m.half B (scale (j+1))) (w y : Record.Box) (f : ℝ → ℝ)
    (n : ℕ) (t : ℝ) :=
  g.meter (scale (j+1)) (curve (j+1) w y (t,f t)) (-β*scale n)

theorem LevelPath.input_lip (h : g.LevelPath J R T w y a u f)
    (e : Ends (β/2) D₀ (j+1) w y) (d : Window D₀ T (scale (j+1))) :
    ∃ C : ℝ≥0, LipschitzOnWith C
      (fun t => (-(scale (j+1)),curve (j+1) w y (t,f t),(0:State))) (Icc 0 1) := by
  obtain ⟨H,hH⟩ := h.lip
  obtain ⟨C,hC,hc⟩ := e.joint_lip d (by linarith only [q.short])
  let D := ‖y.coordinates-w.coordinates‖
  let L : ℝ≥0 := ⟨max H (max C D),H.coe_nonneg.trans (le_max_left _ _)⟩
  have hm : (H : ℝ) ≤ L := le_max_left _ _
  have hn : C ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hd : D ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_⟩
  have hp : 0 ≤ (L:ℝ)*dist t s := mul_nonneg L.coe_nonneg dist_nonneg
  simp only [Prod.dist_eq,dist_self]
  refine max_le hp (max_le (max_le ?_ (max_le ?_ ?_)) hp)
  · exact (hH.dist_le_mul t s).trans (mul_le_mul_of_nonneg_right hm dist_nonneg)
  · rw [Real.dist_eq,Real.dist_eq]
    exact (hc t ht s hs 0).1.trans (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
  change dist (matrix w y t) (matrix w y s) ≤ _
  rw [matrix,matrix,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
    Real.norm_eq_abs,Real.dist_eq,mul_comm]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

theorem LevelPath.meter_lip (h : g.LevelPath J R T w y a u f)
    (e : Ends (β/2) D₀ (j+1) w y) (d : Window D₀ T (scale (j+1)))
    (hs : 1/Real.sqrt (scale (j+1)) ≤ (β/2)/1024)
    {n : ℕ} (hn : j ≤ n) (hn' : n ≤ j+1) :
    ∃ C : ℝ≥0, LipschitzOnWith C (g.levelMeter w y f n) (Icc 0 1) := by
  have hl : scale (j+1) ≤ 2*scale n := by
    rw [scale_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (scale_mono hn) (by norm_num)
  have hu := mul_le_mul_of_nonneg_left (scale_mono hn') (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨hi,hy⟩ := g.meter_index hl hu
  obtain ⟨L,hL,h₀⟩ := g.view_change hi hy
  obtain ⟨C,hC⟩ := h.input_lip e d
  have hr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    g.room_end (h.safe t ht).toInside ((h.safe t ht).small.trans hs)
  refine ⟨⟨L*C,mul_nonneg hL.le C.coe_nonneg⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s ht'
  have hv := (h₀ (hr t ht) (hr s ht')).trans
    (mul_le_mul_of_nonneg_left (hC.dist_le_mul _ ht _ ht') hL.le)
  rw [← mul_assoc L (C:ℝ) (dist t s)] at hv
  simpa only [view,neg_neg,show -(β/2)*(2*scale n) = -β*scale n by ring] using hv

end Gauge
end Critical.Shield.Method.Vary
