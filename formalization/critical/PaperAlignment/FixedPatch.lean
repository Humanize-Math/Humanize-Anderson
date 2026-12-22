import PaperAlignment.FixedMeasured

/-! Second moments of finite differences with the initial point and reference varying. -/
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


include b hmatrix h in
theorem patch_second (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k) :
    ∀ᶠ a : Pair × ℝ in offsets (w,x₀), ∀ F : (ℕ → Ω) → ℝ, Measurable F → (∀ z, |F z| ≤ X^8) →
      Integrable (fun z => (F z*p.pairSlope v k a z)^2) ν₀ ∧
        (∫ z, (F z*p.pairSlope v k a z)^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) := by
  obtain ⟨R,hr,hr',he⟩ := scale_window h
  have hh := ((continuous_fst.tendsto (w,x₀)).eventually (hw.and he)).and hmatrix
  filter_upwards [offsets_base.eventually hh,(pair_move v).eventually hh,self_mem_nhdsWithin]
    with a hl hf hu F hm hb
  obtain ⟨⟨l,hl⟩,h₁⟩ := hl
  obtain ⟨⟨f,hf⟩,h₂⟩ := hf
  have hn : a.2 ≠ 0 := hu
  rw [pairSlope,if_pos (And.intro l (And.intro h₁ (And.intro f h₂)))]
  obtain ⟨hi,hd⟩ := p.fixed_screen_weight_square l b h₁ ha hk hm hb f h₂ hr hr' (hf f) (hl l)
  simp only [testSecant,← mul_div_assoc,div_pow]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_div_assoc]
  have hc' : a.2^2 * ‖v‖^2 / a.2^2 = ‖v‖^2 :=
    mul_div_cancel_left₀ _ (pow_ne_zero _ hn)
  rw [hc',b.account.ambient]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have ht' : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right ht' g.pos.le]


end Shot
end Gauge
end Critical.Shield.Method.Vary
