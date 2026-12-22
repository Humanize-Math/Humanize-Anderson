import PaperAlignment.FixedSquares

/-! Difference quotients of weighted moments at a fixed matrix, outside
the safe event included in the error. -/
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
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

variable (hmatrix : ∀ᶠ u in 𝓝 w, Allows β u x₀)
open Tangent.Truncation
open Tangent (offsets)

include h b hx₀ hmatrix in
theorem fixed_screen_average (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^8)
    (hr : (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      |(∫ z, F z*p.testSecant x₀ w v k u z ∂ν₀) -
        (∫ z in h.safe (g.grid.firstFace (-N/100)), F z*p.testActual h hx₀ v k z ∂ν₀)| ≤
        4*Real.exp (-A) := by
  let E := h.safe (g.grid.firstFace (-N/100))
  let Y := crudePrice m
  let M := Real.exp (Y*A)
  let T := Real.exp ((Y+1)*A)
  let ε := Real.exp (-A)
  let ρ := Real.exp (-(Y+2)*A)
  let d := fun z => F z*p.testActual h hx₀ v k z
  let f := fun u z => F z*p.testSecant x₀ w v k u z
  have ht : 0 < T := Real.exp_pos _
  obtain ⟨h₁,h₂,h₃⟩ := p.fixed_screen_square h b hx₀ hmatrix ha hw hv hk hm hf
  have hd : Tendsto (fun u:ℝ × ℝ => |u.2|) (offsets (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [abs_zero] using
        (continuous_snd.abs.tendsto ((0:ℝ),(0:ℝ))).mono_left
          (show offsets (0:ℝ) ≤ 𝓝 ((0:ℝ),(0:ℝ)) from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact abs_pos.mpr hx
  have h₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), AEStronglyMeasurable (f u) ν₀ := by
    filter_upwards [(p.fixed_screen_meas h hx₀ hmatrix hw v k).filter_mono nhdsWithin_le_nhds] with u hu
    exact (hm.mul hu).aestronglyMeasurable
  have hg : Regular ν₀ (fun u:ℝ × ℝ => f |u.2|) 0 E d M ρ := by
    refine ⟨h.safe_meas p.bound,hr,h₁,h₂,h₃,hd.eventually h₀,?_⟩
    intro θ hθ
    exact (p.fixed_screen_safe (v:=v) h hx₀ k hw hmatrix (hd.comp hθ)).mono fun z hz => tendsto_const_nhds.mul hz
  have hc : Tendsto (fun t:ℝ => ((0:ℝ),t)) (𝓝[>] 0) (offsets (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds),by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (show 0 < u from hu).ne'⟩
  filter_upwards [h₀,p.fixed_screen_secants h b hx₀ hmatrix ha hw hv hk hm hf,
    hc.eventually (hg.compare ht (Real.exp_pos (-A))),self_mem_nhdsWithin] with u hu hx hh hu'
  change |(∫ z, cut T (f |u| z) ∂ν₀) - (∫ z in E, d z ∂ν₀)| ≤ ρ*T+ε+M/T at hh
  have hq : M/T = ε := by unfold M T ε;rw [← Real.exp_sub];congr 1;ring
  have hp : ρ*T = ε := by unfold ρ T ε;rw [← Real.exp_add];congr 1;ring
  rw [abs_of_pos (show 0 < u from hu'),hq,hp] at hh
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


end Shot
end Gauge
end Critical.Shield.Method.Vary
