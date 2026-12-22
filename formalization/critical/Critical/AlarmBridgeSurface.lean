import Critical.AlarmBridgeEdge
import Critical.AlarmBridgeCurve
import Critical.RadialInterior

/-! A physical surface from terminal estimates only. The derivative
is required solely where the course stays inside the margin. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeSurfaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 163000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {A R l r κ C : ℝ} {f : ℝ × ℝ → State}
open Secant.Mass

def terminalTest (f : ℝ × ℝ → State) (t c : ℝ) :=
  terminalValue (s.sample (f (t,c))) P

structure Motion (f : ℝ × ℝ → State) (l r R κ C : ℝ) : Prop where
  positive : 0 < κ
  nonneg : 0 ≤ C
  mass : ∀ t ∈ Icc (0:ℝ) 1, ∃ K : ℝ≥0, LipschitzOnWith K (s.terminalTest f t) (Icc l r)
  motion : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
    ∀ c ∈ Icc l r, |s.terminalTest f t c - s.terminalTest f u c| ≤ C * |t-u|
  bound : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ c : ℝ, c ∈ Ioo l r →
    Interior (s.sample (f (t,c))) P R (s.terminalTest f t c) →
    |s.terminalTest f t c| < R → deriv (s.terminalTest f t) c ≤ -κ

def lifted (f : ℝ × ℝ → State) (l r R A : ℝ) :=
  stretch (fun t c => s.stopped R A (f (t,c))) l r

namespace Ridge
variable {s} (h : s.Ridge J R A) (hf : ContinuousOn f (Rect l r))
    (hs : ∀ z ∈ Rect l r, Trajectory.Body.Safe β J N (f z))

theorem final_value {t c : ℝ} (hz : (t,c) ∈ Rect l r) :
    final (h.sweep hf hs) t c = s.terminalTest f t c := by
  let z := (t,c)
  have he := dimensions s (hs _ hz)
  have hd : s.terminalTest f t c = heightAt (s.sample (f z)) P s.faces.k
      (s.faces.r s.faces.k) / (s.sample (f z)).i.variance := by
    rw [terminalTest,terminalValue,he.1,he.2]
  rw [hd]
  change s.faces.read (fun v => heightAt (s.sample (f v)) P)
    (z,s.faces.r s.faces.k+s.faces.k) / (s.sample (f z)).i.variance = _
  rw [s.faces.read_eq z _ le_rfl (left_mem_Icc.mpr (s.faces.ordered (Nat.le_succ _)))]

theorem estimate (d : s.Motion f l r R κ C) :
    TerminalEstimate (h.sweep hf hs) κ C := by
  have he {t c : ℝ} (ht : t ∈ Icc 0 1) (hc : c ∈ Icc l r) :=
    h.final_value hf hs (show (t,c) ∈ Rect l r from ⟨ht,hc⟩)
  refine ⟨d.positive,d.nonneg,?_,?_,?_⟩
  · intro t ht
    obtain ⟨K,hK⟩ := d.mass t ht
    refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    rw [he ht hx,he ht hy]
    exact hK.dist_le_mul _ hx _ hy
  · intro t ht u hu c hc
    rw [he ht hc,he hu hc]
    exact d.motion t ht u hu c hc
  intro t ht
  filter_upwards [d.bound t ht] with c hc
  intro hi hv
  have hn : final (h.sweep hf hs) t =ᶠ[𝓝 c] s.terminalTest f t := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy
    exact he ht (Ioo_subset_Icc_self hy)
  rw [hn.deriv_eq]
  have hu := retained (s.valid (hs (t,c) ⟨ht,Ioo_subset_Icc_self hi⟩))
    h.positive h.gap (h.radial _ (hs (t,c) ⟨ht,Ioo_subset_Icc_self hi⟩)) hv.le
  have he' : s.stopped R A (f (t,c)) = s.terminalTest f t c := hu.actual
  exact hc hi (by rw [hu.actual] at hu; exact hu) (by rwa [← he'])

def surface (d : s.Motion f l r R κ C)
    (ho : l ≤ r) (hl : ∀ t ∈ Icc 0 1, (h.sweep hf hs).Edge (t,l) 1)
    (hu : ∀ t ∈ Icc 0 1, (h.sweep hf hs).Edge (t,r) (-1)) :
    Surface (s.lifted f l r R A) l r :=
  (h.estimate hf hs d).surface h.positive ho hl hu

end Ridge
end Gauge
end Critical.Shield.Method.Vary

