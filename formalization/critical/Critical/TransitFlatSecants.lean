import Critical.ClockLocalAverage
import Critical.MeterPhysicalRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatSecantInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (p : g.Shot y) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)


variable {v : Input} {k : Grid 4} {X : ℝ}

theorem scale_secant (k : Grid 4) (v : Input) (c u : ℝ) (z : ℕ → Ω) :
    p.modeSecant h (c • v) k u z = c*p.modeSecant h v k (c*u) z := by
  by_cases hc : c = 0
  · subst c
    simp [modeSecant,fixedMode,← p.mode_read h]
  have he : p.fixedMode h (c • v) k u = p.fixedMode h v k (c*u) := by
    funext a
    simp only [fixedMode,Prod.smul_snd,Prod.smul_fst,map_smul,smul_smul,mul_comm u c]
  rw [modeSecant,he,modeSecant,smul_smul,mul_comm u c]
  rw [mul_comm c u,← div_div,mul_div_cancel₀ _ hc]

theorem relative_secant (p : g.Shot (-N/100)) (b : g.ModeScale X N) (ha : N ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (v : Input) (hk : lowProbe k)
    (hr : (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      |(∫ z, p.modeSecant h v k u z ∂ν₀) - p.physicalRow h hw k v| ≤
        (4*Real.exp (-(9*A))) * ‖v‖ := by
  by_cases hv : v = 0
  · subst v
    filter_upwards with u
    have hc (z : ℕ → Ω) : p.modeSecant h 0 k u z = 0 := by
      simpa only [zero_smul,zero_mul] using p.scale_secant h k (0:Input) 0 u z
    simp [hc]
  let c := Real.exp (-(8*A))*‖v‖
  let d := c⁻¹ • v
  have hc : 0 < c := mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hv)
  have he : c • d = v := smul_inv_smul₀ hc.ne' _
  have hd : ‖d‖ ≤ Real.exp (8*A) := by
    rw [show d = c⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_le_iff₀ hc]
    rw [show c = Real.exp (-(8*A))*‖v‖ from rfl,mul_right_comm,Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne',one_mul]
  have ha' := p.scaled_mode_average h b ha hw hd hk (F:=fun _ => 1) measurable_const
    (fun z => (abs_one (α:=ℝ)).le.trans (one_le_pow₀ b.account.one)) hr
  simp only [one_mul] at ha'
  have ht : Tendsto (fun u : ℝ => c*u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul c
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_pos hc hu
  filter_upwards [ht.eventually ha'] with u hu
  have hp := mul_le_mul_of_nonneg_left hu hc.le
  conv_lhs => rw [← he]
  simp_rw [p.scale_secant h,integral_const_mul,map_smul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos hc,p.physicalRow_eq]
  refine hp.trans_eq ?_
  unfold c
  rw [show -(9*A) = -(8*A)+ -A by ring,Real.exp_add]
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
