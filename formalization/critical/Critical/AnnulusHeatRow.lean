import Critical.AnnulusHeatCube

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)
variable {a : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}




/-- The fixed physical tape keeps the original unscaled small-column convention. -/
def flatFactor (A a g : ℝ) (X : Tangent.Match.Velocity MatrixData) :=
  max 1 (‖forward a g X‖ / Real.exp (8*A))

/-- A common directional normalization for every scale. The terminal
directions used by WideRequirement have normalization exactly one. -/
def factor (A a g : ℝ) (X : Tangent.Match.Velocity MatrixData) :=
  if forward a g X = 0 then 1
  else max |X.1| (‖forward a g X‖ / Real.exp (8*A))

theorem factor_one {g : ℝ} (hx : X.1 = 1)
    (hu : ‖direction (reverseVelocity a g X)‖ ≤ Real.exp (8*A)) : factor A a g X = 1 := by
  unfold factor
  split
  · rfl
  rw [hx,abs_one]
  apply max_eq_left
  rw [forward_reverse _ _ _ hx,norm_neg]
  exact (div_le_one (Real.exp_pos _)).mpr hu

theorem factor_pos (A a g : ℝ) (X : Tangent.Match.Velocity MatrixData) :
    0 < factor A a g X := by
  unfold factor
  split
  · exact zero_lt_one
  rename_i h
  exact lt_max_of_lt_right (div_pos (norm_pos_iff.mpr h) (Real.exp_pos _))

/-- The formal block is centered before cutting off exceptional samples.
In particular its expectation is over the entire input law. -/
def cellReading (a r ℓ : ℝ) (X : Tangent.Match.Velocity MatrixData)
    (U : (ℕ → Ω) → UnitTorusOperator) (u : UnitTorus) (z : ℕ → Ω) : ℝ :=
  p.cubeIntegral h r ℓ (p.blockRow h a X U z - ∫ b, p.blockRow h a X U b ∂ν₀) u

theorem cellReading_eq (hi : Integrable (p.blockRow h a X U) ν₀)
    (r ℓ : ℝ) (u : UnitTorus) (z : ℕ → Ω) :
    p.cellReading h a r ℓ X U u z =
      (r^8)⁻¹ * ∫ v in cube r ℓ u, (p.blockEntry h a X U v z -
        ∫ b, p.blockEntry h a X U v b ∂ν₀).re := by
  unfold cellReading cubeIntegral
  congr 1
  apply setIntegral_congr_fun
  · exact (measurableSet_lt (measurable_fst.dist (measurable_const (a:=u)))
      (measurable_const (a:=r/2))).inter
      (measurableSet_le (measurable_fst.dist measurable_snd) (measurable_const (a:=ℓ*r)))
  intro v _
  change _ = (p.cubeEntry h (p.blockRow h a X U z) v -
    (∫ b, p.cubeEntry h (p.blockRow h a X U b) v ∂ν₀)).re
  rw [← p.cubeEntry_mean h _ hi]
  simp only [cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub]

def trim (A t : ℝ) := max (-Real.exp (10*A)) (min (Real.exp (10*A)) t)

theorem trim_le (A t : ℝ) : |trim A t| ≤ Real.exp (10*A) :=
  abs_le.mpr ⟨le_max_left _ _,max_le
    (neg_le_self (Real.exp_pos _).le) (min_le_left _ _)⟩

theorem trim_eq {t : ℝ} (ht : |t| ≤ Real.exp (10*A)) : trim A t = t := by
  rw [trim,min_eq_right (abs_le.mp ht).2,max_eq_right (abs_le.mp ht).1]

structure Row (Ω : Type) [MeasurableSpace Ω] (A : ℝ) where
  read : UnitTorus → (ℕ → Ω) → ℝ
  measured : Measurable (Function.uncurry read)
  bound : ∀ u z, |read u z| ≤ Real.exp (10*A)

instance : Zero (Row Ω A) where
  zero := ⟨fun _ _ => 0,measurable_const,fun _ _ => by rw [abs_zero]; exact (Real.exp_pos _).le⟩

/-- Only use a measurable representative on the retained set. The equality
holds simultaneously for every grid offset, including offset averages. -/
theorem row_for (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hU : MemLp U 128 ν)
    {E : Set (ℕ → Ω)} (he : MeasurableSet E) (hs : E ⊆ h.safe j₀)
    (a r ℓ : ℝ) (X : Tangent.Match.Velocity MatrixData) (c : ℝ) :
    ∃ b : Row Ω A, ∀ᵐ z ∂ν₀, ∀ u,
      b.read u z = E.indicator (fun t => trim A
        (p.cellReading h a r ℓ X U u t / c)) z := by
  have hm : AEStronglyMeasurable (p.blockRow h a X U) ν :=
    (p.blockRow_mem h hw (by decide : (128:ℕ) ≠ 0) (by simpa using hU)).1
  let T (z) := hm.mk _ z - ∫ t, p.blockRow h a X U t ∂ν₀
  have ht : StronglyMeasurable T := hm.stronglyMeasurable_mk.sub stronglyMeasurable_const
  let F (u) (z) := E.indicator (fun t => trim A (p.cubeIntegral h r ℓ (T t) u / c)) z
  have hf : Measurable (Function.uncurry F) := by
    have hu := (p.cubeIntegral_measured h ht r ℓ).div_const c
    exact (measurable_const.max (measurable_const.min hu)).indicator (he.preimage measurable_snd)
  have hb (u z) : |F u z| ≤ Real.exp (10*A) := by
    by_cases hz : z ∈ E
    · simp only [F,Set.indicator_of_mem hz]
      exact trim_le _ _
    simp only [F,Set.indicator_of_not_mem hz,abs_zero]
    exact (Real.exp_pos _).le
  refine ⟨⟨F,hf,hb⟩,?_⟩
  have hh := (ae_restrict_iff' (h.safe_meas p.bound)).mp hm.ae_eq_mk
  filter_upwards [hh] with z hz
  intro u
  by_cases h₁ : z ∈ E
  · simp only [F,h₁,Set.indicator_of_mem,T,← hz (hs h₁),cellReading]
  · simp only [F,Set.indicator_of_not_mem h₁]

theorem row_exists (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hU : MemLp U 128 ν)
    {E : Set (ℕ → Ω)} (he : MeasurableSet E) (hs : E ⊆ h.safe j₀)
    (a r ℓ : ℝ) (X : Tangent.Match.Velocity MatrixData) :
    ∃ b : Row Ω A, ∀ᵐ z ∂ν₀, ∀ u,
      b.read u z = E.indicator (fun t => trim A
        (p.cellReading h a r ℓ X U u t / factor A a w.2.1.2.1 X)) z := 
  p.row_for h hw hU he hs a r ℓ X (factor A a w.2.1.2.1 X)

end Gauge.Shot
end Critical.Shield.Method.Vary

