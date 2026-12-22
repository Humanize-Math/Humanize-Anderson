import PaperAlignment.FixedGraphLimit
import PaperAlignment.FixedSlot

/-! Continuity of the center under simultaneous changes of both matrices. -/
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

variable (hmatrix : ∀ᶠ a : Pair in 𝓝 (w,x₀), Allows β a.1 a.2)
local notation "E₀" => h.safe j₀

open Classical in
def pairProbe (a : Pair) : (ℕ → Ω) → ℝ :=
  if g.Room a.1 ∧ Allows β a.1 a.2 then p.atMatrix a.2 0 a.1 else fun _ => 0

def pairWeight (a : Pair) (z : ℕ → Ω) :=
  p.pairProbe a z - ∫ b, p.pairProbe a b ∂ν₀

theorem pairProbe_meas (a : Pair) : Measurable (p.pairProbe a) := by
  rw [pairProbe]
  split
  · next ha => exact p.atMatrix_meas ha.1 ha.2 0
  exact measurable_const

theorem pairWeight_meas (a : Pair) : Measurable (p.pairWeight a) :=
  (p.pairProbe_meas a).sub measurable_const

include h hx₀ in
theorem pairProbe_eq : p.pairProbe (w,x₀) = p.atMatrix x₀ 0 w := by
  rw [pairProbe,if_pos (show g.Room w ∧ Allows β w x₀ from ⟨h,hx₀⟩)]

include h hx₀ hmatrix in
theorem pairProbe_limit {a : ℕ → Pair} (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (ht : Tendsto a atTop (𝓝 (w,x₀))) :
    ∀ᵐ z ∂ν₀, Tendsto (fun n => p.pairProbe (a n) z) atTop
      (𝓝 (p.atMatrix x₀ 0 w z)) := by
  have ht₁ : Tendsto (fun n => (a n).1) atTop (𝓝 w) := (continuous_fst.tendsto _).comp ht
  have ht₂ : Tendsto (fun n => (a n).2) atTop (𝓝 x₀) := (continuous_snd.tendsto _).comp ht
  have hm := (ht₁.eventually hw).and (ht.eventually hmatrix)
  filter_upwards [continuous_seq p.bound hw ht₁] with z hz
  have hv := (p.graph_limit h hx₀ z 0 ht hm hz 0).1
  have hh := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=torusOperatorMode 1 (0:Grid 4))).inner (𝕜 := ℂ) hv)
  have hc := (ref_continuity (y:=y) 0 hx₀.1).tendsto.comp ht₂
  rw [p.atMatrix_eq h]
  refine (((hc.pow 2).mul hh).sub hc).congr' ?_
  filter_upwards [hm] with n hn
  dsimp only [Function.comp_def]
  rw [pairProbe,if_pos hn,p.atMatrix_eq hn.1,show p.graphVector z 0 (a n) = _
    from p.graphVector_eq hn.1 hn.2 z 0]
  rfl

include h hx₀ hmatrix in
theorem pairWeight_limit {a : ℕ → Pair} (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (ht : Tendsto a atTop (𝓝 (w,x₀))) :
    ∀ᵐ z ∂ν₀, Tendsto (fun n => p.pairWeight (a n) z) atTop
      (𝓝 (p.refFluctuation x₀ w z)) := by
  have hf := p.pairProbe_limit h hx₀ hmatrix hw ht
  have he : Tendsto (fun n => ∫ z, p.pairProbe (a n) z ∂ν₀) atTop
      (𝓝 (∫ z, p.atMatrix x₀ 0 w z ∂ν₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (195^2/(β/2)+195)/t₀)
      (fun n => (p.pairProbe_meas _).aestronglyMeasurable) (integrable_const _) ?_ hf
    intro n
    refine .of_forall fun z => ?_
    rw [pairProbe,Real.norm_eq_abs]
    split
    · next ha => exact p.ref_range ha.1 ha.2 p.shot_unit _
    have hb := q.beta
    have hh := Mass.pos y
    rw [abs_zero]
    positivity
  exact hf.mono fun z hz => hz.sub he


end Shot
end Gauge
end Critical.Shield.Method.Vary
