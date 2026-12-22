import PaperAlignment.FixedInverse
import PaperAlignment.FixedJet

/-! Scale-dependent square estimates at a common measurement. -/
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

private theorem price_factor (hx : 256 ≤ X) :
    2*(8*(1+X^2*2)+2) ≤ X^3 := by
  have hX : 1 ≤ X := by linarith only [hx]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg X),one_le_pow₀ hX (n:=2)]

include b hx₀ in
theorem fixed_screen_cost (f : g.Room u) (hf : Allows β u x₀) (z : ℕ → Ω) :
    ‖reaction (f.contact p.bound p.arc).b t₀ (kinetic x₀) z -
      reaction (c₀).b t₀ (kinetic x₀) z‖ ≤
      X^3 * (Real.exp (historyExponent m*A) * charge X f h z) := by
  let d := f.contact p.bound p.arc
  let T := Real.exp (historyExponent m*A) * charge X f h z
  have hc := covers_dist b.account f h z
  have he : charge X f h z ≤ T := le_mul_of_one_le_left (dist_nonneg.trans hc)
    (Real.one_le_exp_iff.mpr (mul_nonneg (historyExponent_nonneg m) g.pos.le))
  have h₀ := (dist_nonneg.trans hc).trans he
  let j := g.grid.firstFace (-N/100)
  have h₁ (i k) := (f.matrix_dist h i k).trans (hc.trans he)
  have h₂ : ‖d.b.V z - (c₀).b.V z‖ ≤ T :=
    history_exp f h z p.bound (covers_matrix b.account f h z) (covers_field b.account f h z)
  have hu : ‖(c₀).b.V z‖ ≤ X^2 := (h.bounded p.bound _).trans b.spread
  have hL : t₀/β ≤ 1 := time_small b
  have hh : 2*(t₀/β) ≤ 2 := by linarith
  let a := matrixHeat (G x₀) (cube x₀ hx₀.1)
  have hv := VaryMatrix.inverse_compare (d:=d.b) (e:=(c₀).b) (z:=z)
    (a:=a) (b:=a) (s:=d.s)
    f.cube h.cube (f.kinetic_stage j) (h.kinetic_stage j)
    h₀ h₁ h₂ hu (.inl rfl) (p.matrix_inverse f hf z) (p.matrix_inverse h hx₀ z)
    (((p.secure_read f hf).solve z).2.trans hh) (((p.secure_read h hx₀).solve z).2.trans hh)
  exact hv.trans (mul_le_mul_of_nonneg_right (price_factor b.account.large) h₀)

include b hx₀ in
theorem fixed_screen_weight (ha : N ≤ A) (hk : lowProbe k) (hf : ∀ z, |F z| ≤ X^8)
    (f : g.Room (w+θ • v)) (hs : Allows β (w+θ • v) x₀) (z : ℕ → Ω) :
    |F z*(p.atMatrix x₀ k (w+θ • v) z - p.atMatrix x₀ k w z)| ≤
      (X^16 * Real.exp (historyExponent m*A)) * charge X f h z := by
  let d := f.contact p.bound p.arc
  let x := kinetic x₀
  let U := reaction d.b t₀ x z
  let V := reaction (c₀).b t₀ x z
  let T := Real.exp (historyExponent m*A) * charge X f h z
  have hp := b.account.pos
  have hl := dist_nonneg.trans (covers_dist b.account f h z)
  have ht : 0 ≤ T := by unfold T; positivity
  have hv : ‖U-V‖ ≤ X^3*T := p.fixed_screen_cost h b hx₀ f hs z
  have hx : ‖x‖ ≤ 1/8 := hx₀.1
  have hu : |(obs k) U - (obs k) V| ≤ X^3*T := by
    rw [← map_sub]
    exact (obs_cost k _).trans hv
  rw [p.atMatrix_eq f,p.atMatrix_eq h]
  change |F z * (Meter.diagonal (torusOperatorMode 1 k) (refSum t₀ x k) U -
    Meter.diagonal (torusOperatorMode 1 k) (refSum t₀ x k) V)| ≤ _
  rw [Meter.diagonal,Meter.diagonal,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul,abs_mul,abs_pow]
  refine (mul_le_mul (hf z) (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
    (ref_bound b ha hk hx) 2) hu (abs_nonneg _) (by positivity)) (by positivity)
    (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b.account.one
    (by decide : 15 ≤ 16)) ht
  exact le_trans (le_of_eq (show _ = X^15*T by ring)) (h₁.trans_eq (by unfold T; ring))

include b hx₀ in
theorem fixed_screen_weight_square (ha : N ≤ A) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^8)
    (f : g.Room (w+θ • v)) (hs : Allows β (w+θ • v) x₀)
    (hr : 0 < R) (hr' : R ≤ 1)
    (hu : RollingNoise.Box.Fits R f.indexScale) (hv : RollingNoise.Box.Fits R h.indexScale) :
    let Ψ (z : ℕ → Ω) := F z * (p.atMatrix x₀ k (w+θ • v) z - p.atMatrix x₀ k w z)
    Integrable (fun z => Ψ z^2) ν₀ ∧
      (∫ z, Ψ z^2 ∂ν₀) ≤ X^46 * Real.exp (historyExponent m*A)^2 * dist (w+θ • v) w ^ 2 := by
  intro Ψ
  obtain ⟨hi,hd⟩ := charge_second b.account f h hr hr' hu hv
  let H := X^16 * Real.exp (historyExponent m*A)
  have hb (z : ℕ → Ω) : Ψ z ^ 2 ≤ H^2*charge X f h z^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (p.fixed_screen_weight h b hx₀ ha hk hf f hs z) _
  have hx : Integrable (fun z => Ψ z ^ 2) ν₀ := by
    refine (hi.const_mul (H^2)).mono' ?_ (.of_forall fun z => ?_)
    · exact ((hm.mul ((p.atMatrix_meas f hs k).sub (p.atMatrix_meas h hx₀ k))).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨hx,(integral_mono hx (hi.const_mul (H^2)) hb).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by unfold H; ring)

end Shot
end Gauge
end Critical.Shield.Method.Vary
