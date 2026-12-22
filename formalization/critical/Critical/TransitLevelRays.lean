import Critical.TransitLevelFree
import Critical.StripRayDeriv
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelLevelRaysInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Trajectory (NearLip Ray)
variable {v₁ : Input} {X Y : ℝ} {g₁ : Gauge W φ m B N}

theorem FreeLevel.scalar (hs : g₁.FreeLevel x) (h : g₁.Large X N)
    (p : g₁.Shot Y) (hy : Y ≤ -β*N) (hv : ‖v₁‖ ≤ Real.exp (8*N))
    (hc : ∀ a : g₁.Room (-N,x,0), |p.signed a v₁| + 5*Real.exp (-N) ≤ V) :
    Ray (g₁.view Y) (-N,x,0) v₁ V ∧ NearLip (g₁.view Y) (-N,x,0) := by
  let a := hs.around.self_of_nhds
  have he := a.safe_meas p.bound
  have hm : p.Measured (-N,x,0) v₁ V := by
    refine ⟨hv,a,g₁.surface,a.safe (g₁.grid.firstFace Y),g₁.surface_coupled,he,
      hs.rare p hy a,?_,hc a⟩
    filter_upwards [ae_restrict_mem he] with z hz
    exact a.safe_good hz
  obtain ⟨C,hC,hg⟩ := g₁.view_change p.bound p.arc
  exact ⟨(p.local_ray hs.around (hm.balanced h.account hs.around)).ray,
    C,hC,{u | g₁.Room u},hs.around,fun _ hu _ hv => hg hu hv⟩

theorem FreeLevel.pinned (hs : g₁.FreeLevel x) (h : g₁.Large X N)
    (p : g₁.Shot (-Critical.Budget.a*N)) (hy : -Critical.Budget.a*N ≤ -β*N)
    (hv : ‖v₁‖ ≤ Real.exp (8*N))
    {F : Fourier → ℝ} (hf : RealAxis.Controlled N F)
    (hc : ∀ a : g₁.Room (-N,x,0), |p.signedStill a v₁ F| + 5*Real.exp (-N) ≤ V) :
    Ray (g₁.still N F) (-N,x,0) v₁ V ∧ NearLip (g₁.still N F) (-N,x,0) := by
  exact ⟨(p.pinned_ray h hf hs.around hv (hs.rare p hy _) (hc _)).ray,
    p.near_still h hf hs.around⟩

end Gauge
end Critical.Shield.Method.Vary
