import PaperAlignment.FixedGraphLimit

/-! Compactness in the ten independent coordinates of the measuring matrix.
Centering at a point leaves room to move both arguments. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace y
open Tangent
variable {x₁ : State}

def Band (w : Input) (δ : ℝ) : Set State :=
  {x | ‖x‖ ≤ 1 ∧ ‖kinetic x‖ ≤ 1/16 ∧ ∀ i j, |G w.2.1 i j - G x i j| ≤ δ}

theorem band_compact (w : Input) (δ : ℝ) : IsCompact (Band w δ) := by
  have hc : IsClosed (Band w δ) := by
    refine (isClosed_le continuous_id.norm continuous_const).inter
      ((isClosed_le (show Continuous (fun x : State => ‖kinetic x‖) by fun_prop)
        continuous_const).inter ?_)
    change IsClosed {x : State | ∀ i j, |G w.2.1 i j-G x i j| ≤ δ}
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_const.sub (continuous_G i j)).abs continuous_const
  refine (isCompact_closedBall (0:State) 1).of_isClosed_subset hc ?_
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using hx.1

theorem band_interior (hb : 0 < β) (hx : x₀ ∈ Band w (β/512)) :
    ∀ᶠ a : Pair in 𝓝 (w,x₀), Allows β a.1 a.2 := by
  have hc : ∀ᶠ a : Pair in 𝓝 (w,x₀), ‖kinetic a.2‖ ≤ 1/8 :=
    (show Continuous (fun a : Pair => ‖kinetic a.2‖) by fun_prop).tendsto (w,x₀) |>.eventually
      (ge_mem_nhds (hx.2.1.trans_lt (by norm_num)))
  have he : ∀ᶠ a : Pair in 𝓝 (w,x₀), ∀ i j, |G a.1.2.1 i j - G a.2 i j| ≤ β/256 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hf : Continuous (fun a : Pair => |G a.1.2.1 i j - G a.2 i j|) :=
      (((continuous_G i j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).sub
        ((continuous_G i j).comp continuous_snd)).abs
    exact (hf.tendsto (w,x₀)).eventually (ge_mem_nhds ((hx.2.2 i j).trans_lt (by linarith)))
  exact hc.and he

theorem band_include (hb : 0 < β) (w : Input) :
    ∀ᶠ u in 𝓝 w, Band u (β/1024) ⊆ Band w (β/512) := by
  have he : ∀ᶠ u in 𝓝 w, ∀ i j, |G w.2.1 i j - G u.2.1 i j| ≤ β/1024 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hf : Continuous (fun a : Input => |G w.2.1 i j - G a.2.1 i j|) :=
      (continuous_const.sub ((continuous_G i j).comp (continuous_fst.comp continuous_snd))).abs
    exact (hf.tendsto w).eventually (ge_mem_nhds
      (show |G w.2.1 i j-G w.2.1 i j| < β/1024 by rw [sub_self,abs_zero]; positivity))
  filter_upwards [he] with u hu x hx
  refine ⟨hx.1,hx.2.1,fun i j => (abs_sub_le _ (G u.2.1 i j) _).trans ?_⟩
  linarith only [hu i j,hx.2.2 i j]


end Shot
end Gauge
end Critical.Shield.Method.Vary
