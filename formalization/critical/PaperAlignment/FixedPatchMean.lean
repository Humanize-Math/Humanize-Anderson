import PaperAlignment.FixedPatch

/-! Compare the ordinary difference quotient to a single safe-event integral.
The safe event is frozen at the original point. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace (-N/100)
open Tangent
variable {x₁ : State}

variable (hmatrix : ∀ᶠ a : Pair in 𝓝 (w,x₀), Allows β a.1 a.2)
local notation "E₀" => h.safe j₀


open Tangent.Truncation

theorem patch_expectation {f : Pair × ℝ → (ℕ → Ω) → ℝ} {Y c : ℝ}
    (hg : Truncation.Measured ν₀ f (w,x₀) A Y c)
    (hs : ∀ᶠ u in offsets (w,x₀), Integrable (fun z => f u z^2) ν₀ ∧
        (∫ z, f u z^2 ∂ν₀) ≤ Real.exp (Y*A)) :
    ∀ᶠ u in offsets (w,x₀), |(∫ z, f u z ∂ν₀) - c| ≤ 4*Real.exp (-A) := by
  obtain ⟨E,d,hg,rfl⟩ := hg
  let M := Real.exp (Y*A)
  let T := Real.exp ((Y+1)*A)
  let ε := Real.exp (-A)
  let ρ := Real.exp (-(Y+2)*A)
  have ht : 0 < T := Real.exp_pos _
  filter_upwards [hg.samples,hs,hg.compare ht (Real.exp_pos (-A))] with u hu hx hh
  change |(∫ z, cut T (f u z) ∂ν₀) - (∫ z in E, d z ∂ν₀)| ≤ ρ*T+ε+M/T at hh
  have hq : M/T = ε := by unfold M T ε;rw [← Real.exp_sub];congr 1;ring
  have hp : ρ*T = ε := by unfold ρ T ε;rw [← Real.exp_add];congr 1;ring
  rw [hq,hp] at hh
  have hi : Integrable (f u) ν₀ := by
    refine (hx.1.add (integrable_const 1)).mono' hu (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    change |f u z| ≤ f u z^2+1
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (f u z+1/2)],
      by nlinarith only [sq_nonneg (f u z-1/2)]⟩
  have hs := Tangent.Truncation.cost (M:=M) ht (hi.integrableOn (s:=Set.univ))
    hx.1.integrableOn (by rw [setIntegral_univ]; exact hx.2)
  rw [setIntegral_univ,setIntegral_univ,hq,abs_sub_comm] at hs
  exact (abs_sub_le _ _ _).trans ((add_le_add hs hh).trans_eq (by unfold ε;ring))


include b hmatrix h in
theorem patch_uniform_square (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k) :
    ∀ᶠ a : Pair × ℝ in offsets (w,x₀),
      Integrable (fun z => p.pairSlope v k a z^2) ν₀ ∧
        (∫ z, p.pairSlope v k a z^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) := by
  filter_upwards [p.patch_second h b hmatrix ha hw hv hk] with a hh
  simpa only [one_mul] using hh (fun _ => 1) measurable_const
    (fun z => (abs_one (α:=ℝ)).le.trans (one_le_pow₀ b.account.one))

include b hmatrix h in
theorem patch_mixed_square (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) :
    ∀ᶠ a : Pair × ℝ in offsets (w,x₀),
      Integrable (fun z => p.weightedSlope v a z^2) ν₀ ∧
        (∫ z, p.weightedSlope v a z^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) := by
  have hh := ((continuous_fst.tendsto (w,x₀)).eventually hw).and hmatrix
  filter_upwards [offsets_base.eventually hh,p.patch_second h b hmatrix ha hw hv (k:=0) (Or.inl rfl)]
    with a hl ht
  refine ht _ (p.pairWeight_meas a.1) ?_
  unfold pairWeight
  rw [p.pairProbe_eq hl.1 hl.2]
  exact p.fixed_screen_centered_bound hl.1 b hl.2 ha


end Shot
end Gauge
end Critical.Shield.Method.Vary
