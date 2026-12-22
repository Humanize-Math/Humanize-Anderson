import PaperAlignment.FixedPatchMean
import PaperAlignment.FixedPatchVariance

/-! First-order bounds with simultaneous perturbations of the base point and the reference. -/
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


variable {ε : ℝ}

include b hmatrix in
theorem patch_mean (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k)
    (hr : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hs : p.AtReference h hx₀ v ε) :
    ∀ᶠ a : Pair × ℝ in offsets (w,x₀),
      |(∫ z, p.atMatrix a.1.2 k (a.1.1 + a.2 • v) z ∂ν₀) -
        (∫ z, p.atMatrix a.1.2 k a.1.1 z ∂ν₀)| ≤ (ε+4*Real.exp (-A))*|a.2| := by
  have hh := patch_expectation (p.measured_ref_field h b hx₀ hmatrix ha hw hv hr k hk)
    (p.patch_uniform_square h b hmatrix ha hw hv hk)
  have hc := ((continuous_fst.tendsto (w,x₀)).eventually hw).and hmatrix
  filter_upwards [offsets_base.eventually hc,(pair_move v).eventually hc,hh,self_mem_nhdsWithin]
    with a hl hf hu hn
  have ht : a.2 ≠ 0 := hn
  have he := (abs_sub_abs_le_abs_sub (∫ z, p.pairSlope v k a z ∂ν₀)
    (∫ z in (E₀), p.testActual h hx₀ v k z ∂ν₀)).trans hu
  have he' : |∫ z, p.pairSlope v k a z ∂ν₀| ≤ ε+4*Real.exp (-A) := by
    linarith only [he,hs.field k hk]
  have hi := (p.atMatrix_lp hl.1 hl.2 k).integrable (by norm_num)
  have hj := (p.atMatrix_lp hf.1 hf.2 k).integrable (by norm_num)
  simp only [pairSlope,if_pos (And.intro hl.1 (And.intro hl.2 hf)),testSecant,
    integral_div,integral_sub hj hi,abs_div,div_le_iff₀ (abs_pos.mpr ht)] at he'
  exact he'

include b hmatrix in
theorem patch_var (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (he : 0 ≤ ε)
    (hr : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hs : p.AtReference h hx₀ v ε) :
    ∀ᶠ a : Pair × ℝ in offsets (w,x₀),
      |variance (p.atMatrix a.1.2 0 (a.1.1 + a.2 • v)) ν₀ -
        variance (p.atMatrix a.1.2 0 a.1.1) ν₀| ≤ 3*(ε+4*Real.exp (-A))*|a.2| := by
  have hh := patch_expectation (p.measured_ref_mixed h b hx₀ hmatrix ha hw hv hr)
    (p.patch_mixed_square h b hmatrix ha hw hv)
  have hc := ((continuous_fst.tendsto (w,x₀)).eventually hw).and hmatrix
  have hM : ∀ᶠ a : Pair × ℝ in 𝓝 ((w,x₀),(0:ℝ)),
      Real.exp (crudePrice m*A)*|a.2| ≤ ε+4*Real.exp (-A) :=
    (continuous_const.mul continuous_snd.abs).continuousAt.eventually (ge_mem_nhds
      (show Real.exp (crudePrice m*A)*|(0:ℝ)| < ε+4*Real.exp (-A) by
        rw [abs_zero,mul_zero];positivity))
  filter_upwards [offsets_base.eventually hc,(pair_move v).eventually hc,hh,self_mem_nhdsWithin,
    hM.filter_mono nhdsWithin_le_nhds,p.patch_uniform_square h b hmatrix ha hw hv (k:=0) (Or.inl rfl)]
    with a hl hf hu hn hM' hd
  have ht : a.2 ≠ 0 := hn
  have he' := (abs_sub_abs_le_abs_sub (∫ z, p.weightedSlope v a z ∂ν₀)
    (∫ z in (E₀), p.atCentered x₀ w z*p.testActual h hx₀ v 0 z ∂ν₀)).trans hu
  have hsmall : |∫ z, p.weightedSlope v a z ∂ν₀| ≤ ε+4*Real.exp (-A) := by
    linarith only [he',hs.mixed]
  refine patch_variance (p.atMatrix_lp hl.1 hl.2 _) (p.atMatrix_lp hf.1 hf.2 _) ht hM' ?_ ?_
  · rw [pairSlope,if_pos (And.intro hl.1 (And.intro hl.2 hf))] at hd
    exact hd.2
  simp only [weightedSlope,pairWeight,p.pairProbe_eq hl.1 hl.2,pairSlope,
    if_pos (And.intro hl.1 (And.intro hl.2 hf))] at hsmall
  exact hsmall


end Shot
end Gauge
end Critical.Shield.Method.Vary
