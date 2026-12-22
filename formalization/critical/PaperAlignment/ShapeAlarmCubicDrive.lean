import PaperAlignment.ShapeSolveFee
import Critical.TangentThirdFixedApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicDrive : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open Tangent Gauge.Shot
open Outer.Residual
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "s₀" => (F.pinned r₀)
variable {y l R L K C J M τ σ ρ κ : ℝ} {E : Set (ℕ → Ω)}
  {x x' : UnitTorus} {f g : H}

/-- A one-sided angular chord. Both endpoints, including their tapes, use
the same physical mesh. The time coordinate of the tangent is fixed. -/
structure ShapeDrive (F : ShapeGauges W φ ψ m B A) (r₀ : Shape)
    (w v : Input) (l : ℝ) where
  home : (F.pinned r₀).Room w
  step : ℕ → ℝ
  ray : ℕ → Shape
  fixed : v.1 = 0
  ne : ∀ n, step n ≠ 0
  tends : Tendsto step atTop (𝓝 0)
  speed : ∀ n, (ray n).val = r₀.val + step n*l
  along : ∀ n, (F.pinned (ray n)).Room (w + step n • v)

theorem shapeDrive_exists (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (hv : v.1 = 0)
    (l : ℝ) : Nonempty (ShapeDrive F r₀ w v l) := by
  obtain ⟨step,ray,hn,ht,hr,ha⟩ := angular_ray hw v l
  exact ⟨⟨hw.self_of_nhds,step,ray,hv,hn,ht,hr,ha⟩⟩

namespace ShapeDrive
variable (d : ShapeDrive F r₀ w v l)

def index : ℕ → Cutoff
  | 0 => d.home.data.i
  | n+1 => (d.along n).data.i

def profile : ℕ → UnitTorusMollifier
  | 0 => segment φ ψ r₀.val r₀.property
  | n+1 => segment φ ψ (d.ray n).val (d.ray n).property

def trace (j : ℕ) := Paths.mixed W d.profile m F.grid d.index j

theorem trace_meas (j : ℕ) : Measurable (d.trace j) :=
  Paths.mixed_meas W d.profile m F.grid d.index j

theorem fixed_time (n : ℕ) : (w + d.step n • v).1 = w.1 := by simp [d.fixed]

theorem padding (hj : j < F.grid.k) (hy : y ∈ F.grid.arc j)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (n : ℕ) :
    m.padding (d.profile n) (d.index n) F.grid j ≤
      max (max φ.radius ψ.radius) 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y)) := by
  have he := d.home.read_padding hj hy hu
  cases n with
  | zero => exact he
  | succ k =>
    have hh : (d.index (k+1)).ε = d.home.data.i.ε := by
      rw [index,Room.data,Room.data,record_scale,record_scale,d.fixed_time]
    unfold Method.padding
    rw [hh]
    exact he

def shifted (j : ℕ) (u : ℕ → Tape j) (n : ℕ) :=
  (d.step n)⁻¹ • (((d.along n).play j j).V (u (n+1)) - (d.home.play j j).V (u 0))

def change (j : ℕ) (u : ℕ → Tape j) (n : ℕ) :=
  d.shifted j u n - (d.step n)⁻¹ •
    (((d.along n).play j 0).V (u (n+1)) - (d.home.play j 0).V (u 0))

theorem change_meas (j n : ℕ) :
    StronglyMeasurable (fun u => d.change j u n) :=
  by
    have h₀ (l : ℕ) : StronglyMeasurable
        (fun u : ℕ → Tape j => (d.home.play j l).V (u 0)) :=
      (d.home.play_measurable j l).comp_measurable (measurable_pi_apply 0)
    have h₁ (l : ℕ) : StronglyMeasurable
        (fun u : ℕ → Tape j => ((d.along n).play j l).V (u (n+1))) :=
      ((d.along n).play_measurable j l).comp_measurable (measurable_pi_apply (n+1))
    have h₂ (l : ℕ) : StronglyMeasurable (fun u : ℕ → Tape j => (d.step n)⁻¹ •
        (((d.along n).play j l).V (u (n+1)) - (d.home.play j l).V (u 0))) :=
      ((h₁ l).sub (h₀ l)).const_smul (d.step n)⁻¹
    exact (h₂ j).sub (h₂ 0)

theorem change_eq (j : ℕ) (z : ℕ → Ω) (n : ℕ) :
    d.change j (d.trace j z) n =
      (d.step n)⁻¹ • ((F.pinned (d.ray n)).potentialAt j (w+d.step n • v) z-(s₀).potentialAt j w z) -
      (d.step n)⁻¹ • ((F.pinned (d.ray n)).potentialAt 0 (w+d.step n • v) z-(s₀).potentialAt 0 w z) := by
  rw [← (d.along n).play_current j z,← d.home.play_current j z,
    ← (d.along n).play_bottom j z,← d.home.play_bottom j z]
  rfl

def excess (j : ℕ) (z : ℕ → Ω) : Op :=
  d.home.velocity v z (d.home.shapeJet φ ψ v l z) j - d.home.shapeJet φ ψ v l z

theorem limit (hj : j ≤ F.grid.k) :
    ∀ᵐ z ∂(ν₀).restrict (d.home.safe j),
      Tendsto (d.change j (d.trace j z)) atTop (𝓝 (d.excess j z)) := by
  let a := fun k => w + d.step k • v
  have hc : Chord d.step (fun k => (d.ray k).val) (fun _ => r₀.val) r₀.val l := by
    rw [show (fun k => (d.ray k).val) = (fun k => r₀.val + d.step k • l) from funext d.speed]
    exact Chord.directional _ (.of_forall d.ne) d.tends tendsto_const_nhds
  have hb : Chord d.step a (fun _ => w) w v :=
    Chord.directional _ (.of_forall d.ne) d.tends tendsto_const_nhds
  have ht (i : ℕ) (hi : i ≤ F.grid.k) := shape_velocity (rᵦ := fun _ => r₀) d.home d.along
    (fun _ => d.home) d.fixed_time (fun _ => rfl) hc hb hi
  filter_upwards [ae_restrict_of_ae (ht j hj),ae_restrict_of_ae (ht 0 (Nat.zero_le _)),
    ae_restrict_mem (d.home.safe_meas hj)] with z hz hz' hmem
  have h₀ : z ∈ d.home.safe 0 := by
    intro h₀
    rcases h₀ with he|he
    · exact hmem (Or.inl he)
    · simp at he
  refine ((hz hmem).vel.sub (hz' h₀).vel).congr (fun n => ?_)
  exact (d.change_eq j z n).symm

end ShapeDrive
end ShapeGauges
end Critical.Shield.Method.Vary
end
