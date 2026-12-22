import Critical.ClockDiagonalSquare
import Critical.MeterTruncation

/-! Comparing the full means with their signed, safe-history derivatives. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable {X : ℝ} (p : g.Shot (-N/100)) (h : g.Room w) (b : g.Large X N)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)



variable {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ}
open Tangent.Truncation
open Tangent (offsets)

private theorem abs_le_abs_add_abs_sub (a b : ℝ) : |a| ≤ |b| + |a-b| := by
  linarith only [abs_sub_abs_le_abs_sub a b]

include b in
theorem mode_average (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^8)
    (hr : (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      |(∫ z, F z*p.modeSecant h v k u z ∂ν₀) -
        (∫ z in h.safe (g.grid.firstFace (-N/100)), F z*p.actualMode h v k z ∂ν₀)| ≤
        4*Real.exp (-A) := by
  let E := h.safe (g.grid.firstFace (-N/100))
  let Y := crudePrice m
  let M := Real.exp (Y*A)
  let T := Real.exp ((Y+1)*A)
  let ε := Real.exp (-A)
  let ρ := Real.exp (-(Y+2)*A)
  let d := fun z => F z*p.actualMode h v k z
  let f := fun u z => F z*p.modeSecant h v k u z
  have ht : 0 < T := Real.exp_pos _
  obtain ⟨h₁,h₂,h₃⟩ := p.mode_square h b ha hw hv hk hm hf
  have hd : Tendsto (fun u:ℝ × ℝ => |u.2|) (offsets (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [abs_zero] using
        (continuous_snd.abs.tendsto ((0:ℝ),(0:ℝ))).mono_left
          (show offsets (0:ℝ) ≤ 𝓝 ((0:ℝ),(0:ℝ)) from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact abs_pos.mpr hx
  have h₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), AEStronglyMeasurable (f u) ν₀ := by
    filter_upwards [(p.secant_meas h v k).filter_mono nhdsWithin_le_nhds] with u hu
    exact (hm.mul hu).aestronglyMeasurable
  have hg : Regular ν₀ (fun u:ℝ × ℝ => f |u.2|) 0 E d M ρ := by
    refine ⟨h.safe_meas p.bound,hr,h₁,h₂,h₃,hd.eventually h₀,?_⟩
    intro θ hθ
    exact (p.safe_limit (v:=v) h k hw (hd.comp hθ)).mono fun z hz => tendsto_const_nhds.mul hz
  have hc : Tendsto (fun t:ℝ => ((0:ℝ),t)) (𝓝[>] 0) (offsets (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds),by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (show 0 < u from hu).ne'⟩
  filter_upwards [h₀,p.mode_secants h b ha hw hv hk hm hf,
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

include b in
theorem mode_averages {ε : ℝ} (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A))
    (hr : (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A)) (hs : p.Physical h v ε) :
    (∀ k, lowProbe k → ∀ᶠ u in 𝓝[>] (0:ℝ),
      |∫ z, p.modeSecant h v k u z ∂ν₀| ≤ ε+4*Real.exp (-A)) ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ),
        |∫ z, p.diagCenteredMode w z*p.modeSecant h v 0 u z ∂ν₀| ≤ ε+4*Real.exp (-A) := by
  constructor
  · intro k hk
    have hh := p.mode_average h b ha hw hv hk (F:=fun _ => 1) measurable_const
      (fun z => (abs_one (α:=ℝ)).le.trans (one_le_pow₀ b.account.one)) hr
    simp only [one_mul] at hh
    filter_upwards [hh] with u hu
    exact (abs_le_abs_add_abs_sub _ _).trans (add_le_add (hs.field k hk) hu)
  have hc (z : ℕ → Ω) : |p.diagCenteredMode w z| ≤ X^8 :=
    (p.centered_bound h b z).trans (pow_le_pow_right₀ b.account.one (by decide : 6 ≤ 8))
  filter_upwards [p.mode_average h b ha hw hv (k:=0) (Or.inl rfl) (p.centered_meas w) hc hr]
    with u hu
  exact (abs_le_abs_add_abs_sub _ _).trans (add_le_add hs.mixed hu)

end Shot
end Gauge
end Critical.Shield.Method.Vary
