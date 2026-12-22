import Critical.FastWaveLine
import Critical.TransitLevelSpeeds
import Critical.StripRayDeriv
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelVelocityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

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

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




def levelState (j : ℕ) (w y : Record.Box) (f : ℝ → ℝ) (t : ℝ) : State :=
  curve (j+1) w y (t,f t)

def levelInput (j : ℕ) (w y : Record.Box) (f : ℝ → ℝ) (t : ℝ) : Input :=
  (-scale (j+1),levelState j w y f t,0)

def levelVelocity (j : ℕ) (w y : Record.Box) (f : ℝ → ℝ) (t : ℝ) : Input :=
  (0,(deriv f t,deriv (couplingAt (j+1) w y) t,y.coordinates - w.coordinates),0)

structure LevelPoint (g : Gauge W φ m.half B (scale (j+1))) (w y : Record.Box)
    (f : ℝ → ℝ) (t : ℝ) : Prop where
  velocity : HasDerivAt (levelInput j w y f) (levelVelocity j w y f t) t
  line : g.Line (levelState j w y f) t (deriv (couplingAt (j+1) w y) t)
  fixed : HasDerivAt (fun s => terminalValue (g.sample (levelState j w y f s)) P) 0 t

theorem LevelPath.points (h : g.LevelPath J R T w y a u f)
    (e : Ends (β/2) D₀ (j+1) w y) (d : Window D₀ T (scale (j+1))) :
    ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y f t := by
  have hb : β/2 ≤ 1 := by linarith only [q.short]
  obtain ⟨H,hH⟩ := h.lip
  let b := levelState j w y f
  have hi (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Inside (scale (j+1)) (b s) :=
    (h.safe s hs).toInside
  obtain ⟨C,hC,hc⟩ := e.joint_lip d hb
  have hl : LipschitzOnWith ⟨C,hC⟩ (fun t => (b t).2.1) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact (hc x hx z hz 0).1
  filter_upwards [hH.ae_differentiableAt_real,g.clamp_regularity hi ⟨_,hl⟩] with t hf hv ht
  have hg := ((e.coupling_smooth d hb (Ioo_subset_Icc_self ht)).1.differentiableAt le_rfl).hasDerivAt
  have hm : HasDerivAt (matrix w y) (y.coordinates-w.coordinates) t := by
    simpa only [one_smul,matrix] using
      (((hasDerivAt_id' t).smul_const (y.coordinates-w.coordinates)).const_add w.coordinates)
  refine ⟨(hasDerivAt_const t (-scale (j+1))).prodMk
    ((hf.hasDerivAt.prodMk (hg.prodMk hm)).prodMk (hasDerivAt_const t (0:State))),
    ⟨hi,⟨_,hl⟩,hg,hf,hv ht⟩,?_⟩
  apply (hasDerivAt_const t u).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (h.level s (Ioo_subset_Icc_self hs)).actual.symm

end Gauge
end Critical.Shield.Method.Vary
