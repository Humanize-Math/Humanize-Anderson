import Critical.TangentDuoSuffixPair
import Critical.TangentDuoSuffixRates

/-! Final logarithmic layer: the direct angular projection estimate is
cheaper than the boundary slope. In the interior, undoing the trace
correction costs only the ordinary covariance divided by the scale. -/
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


open LinearFlow.Meter TwoLoop.Return.Difference.Fourth

open TwoLoop TwoLoop.Return.Difference
open Tangent.Match (indices)
variable {J : Coordinates.Kinetic}
local notation "dir" => TwoLoop.Return.Difference.direction

variable {k : I} {d : ℂ} {Q G D : ℝ}




open Origin
variable {N σ r T U R K : ℝ}
local notation "H" => Origin.root N

theorem Wide.log_margin (hn : Wide N) (hs : 0 ≤ σ) (hu : 4*U ≤ H^20) :
    Real.exp ((T-Real.log N/2)-T)*(U*σ) ≤ tangentSize H σ/4 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by unfold Origin.root; positivity
  have he : Real.exp ((T-Real.log N/2)-T) = (H^50)⁻¹ := by
    unfold Origin.root
    rw [←Real.rpow_mul_natCast hp.le,Real.rpow_def_of_pos hp,←Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [he,tangentSize]
  rw [←div_eq_inv_mul,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ σ * H^30 by positivity)]

theorem Wide.last_rate (hn : Wide N) (hs : 0 ≤ σ) (hy : T-Real.log N/2 ≤ t) :
    4128*(σ/H^39) ≤ endSlope 1 N σ r T t 0 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hv := zero_lt_one.trans_le hh
  have he : (H^25)⁻¹ ≤ Real.exp ((t-T)/2) := by
    unfold Origin.root
    rw [←Real.rpow_mul_natCast hp.le,Real.rpow_def_of_pos hp,←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [hy]
  have h₁ : 4128 ≤ H^14 := (show 4128 ≤ H by linarith only [hn.2.1]).trans
    (le_self_pow₀ hh (by decide))
  refine (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ σ/H^39 by positivity)).trans ?_
  rw [show H^14*(σ/H^39) = σ*(H^25)⁻¹ by field_simp; ring]
  simp only [endSlope,one_mul,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left (by positivity))) hs

theorem Wide.first_rate (hn : Wide N) (hs : 0 ≤ σ) :
    pairSize N (packet N σ) r t ≤ endSlope 1 N σ r T t 0 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hv := zero_lt_one.trans_le hh
  simp only [pairSize,packet,endSlope,one_mul,mul_zero,add_zero]
  have he : H^4*σ/H^8 ≤ σ := (div_le_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh (by decide : 4 ≤ (8:ℕ))) hs).trans_eq
      (mul_comm _ _))
  exact mul_le_mul he (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity) hs

theorem Directions.bends (ha : Directions μ a t V J D) (hh : 0 ≤ U) (hn : 0 < N)
    (hc : ∀ l, ‖C μ V l‖ ≤ Real.exp (TwoLoop.Physical.Projection.rate l*radiusTime t) * (U/N)) :
    Bends μ t V (D + 2048*(U/N)*‖J‖) := by
  intro i j l
  let k := dir i j
  let δ : ℂ := metricSymbol J k
  let s := radiusTime t
  have hp : 0 < s := pos t
  have hd : ‖δ‖ ≤ 512*‖J‖ := (show Low k from direction_bound i j).symbol J
  have hδ : damping s l * ‖2*factor a t*δ*C μ V l‖ ≤ 2048*(U/N)*‖J‖ * weight s l := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    have hb := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (factor_norm a t)
      zero_le_two) hd (norm_nonneg _) (by positivity)) (hc l) (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left hb (damping_pos s l).le).trans ?_
    have hw := TwoLoop.Physical.Character.Pin.loop_weight l t
    exact le_trans (le_of_eq (show _ = 2048*(U/N)*‖J‖ *
      (s*(damping s l * Real.exp (TwoLoop.Physical.Projection.rate l*radiusTime t))) by ring))
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have he : transverse μ V k l = contrast μ a t V δ k l - 2*factor a t*δ*C μ V l := by
    unfold transverse contrast gap marked
    ring
  rw [he,add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (damping_pos s l).le).trans ?_
  rw [mul_add]
  exact add_le_add (ha i j l) hδ

theorem Bends.increase (ha : Bends μ t V D) (he : D ≤ K) : Bends μ t V K :=
  fun i j l => (ha i j l).trans (mul_le_mul_of_nonneg_right he (weight_pos (pos _) _).le)

def traceBudget (C R U : ℝ) := matrixBudget C R 1 + 128*Stay.traceMass*2048*U

theorem traceBudget_nonneg {C : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R) (hu : 0 ≤ U) :
    0 ≤ traceBudget C R U := by
  have ha := Stay.traceMass_nonneg
  unfold traceBudget matrixBudget
  positivity

theorem Wide.force_price (hw : Wide N) (ht : t ≤ T) (hu : 0 ≤ U) (hs : 0 ≤ σ) (hr : 0 ≤ R)
    {A : ℝ} (hA : 0 ≤ A) (hk : traceBudget U R A ≤ K) {L : ℝ} (hl : 0 ≤ L) :
    128*Stay.traceMass*(endSlope 1 N σ r T t 0 + 2048*(A/N)*L) +
        2*edgePrice (radiusTime t) (meanSize H) (endMass N σ U t T) 0 +
        1024*(2*(320*R+1)/N)*L ≤ endSlope K N σ r T t L := by
  have hp := zero_lt_one.trans_le hw.1
  have he := hw.end_price (r:=r) ht hu hs hr zero_le_one (le_refl (matrixBudget U R 1)) hl
  have hx : 0 ≤ 128*Stay.traceMass*2048*A :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Stay.traceMass_nonneg) (by norm_num)) hA
  have hlim : endSlope (traceBudget U R A) N σ r T t L ≤ endSlope K N σ r T t L := by
    unfold endSlope
    gcongr
  refine le_trans ?_ hlim
  have h₀ := mul_nonneg (mul_nonneg hx hs)
    (show 0 ≤ 1/N + Real.exp (r-t) + Real.exp ((t-T)/2) by positivity)
  unfold traceBudget endSlope
  unfold endSlope at he
  simp only [div_eq_mul_inv] at he h₀ ⊢
  linarith only [he,h₀]

end Critical.Tangent.Cubic.Feed

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance suffixOuterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)



open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

open Cubic.Feed (contrast gap factor packet limitAt)

theorem Evidence.last_bend {V : Cubic.Channels (ℕ → Ω)} (e : Evidence law₀ V (radiusTime y) N σ)
    (hu : radiusTime y ≤ 1/16) (hn : Wide N) (hs : 0 ≤ σ) (hy : T-Real.log N/2 ≤ y) :
    Cubic.Feed.Bends law₀ y V (Cubic.Feed.endSlope 1 N σ r T y 0) := by
  intro i j l
  let k := TwoLoop.Return.Difference.direction i j
  have hk : Low k := TwoLoop.Return.Difference.direction_bound i j
  let s := radiusTime y
  have hp : 0 < s := Alarm.Mass.pos y
  have hN := zero_lt_one.trans_le hn.1
  obtain ⟨U,hh,hv,hc,hq,_⟩ := e
  have h₀ : ‖Cubic.Feed.marked law₀ (slots s V) 0 l‖ ≤ σ/(H₀)^39 := by
    rw [← show bands U = slots s V from hv]
    have hh₁ : 0 < H₀ := by linarith only [hn.2.1]
    have hx : 0 ≤ Cubic.allowanceScale N * (1/Real.sqrt N) * duoScale N σ := by
      unfold Cubic.allowanceScale duoScale
      positivity
    exact (Cubic.Warm.read_bound hx ((hh.couple hh (0,l) (l,0)).trans hc.second')).trans
      (hn.initial_duo_price hs)
  have he : ‖angular (fun i => Cubic.Feed.marked law₀ (slots s V) i l) k‖ ≤
      2048*(s*(σ/(H₀)^39)) := by
    rw [← show bands U = slots s V from hv]
    refine (second_duo hh hp hk l).trans (mul_le_mul_of_nonneg_left
      (hq.trans (mul_le_mul_of_nonneg_left ?_ hp.le)) (by norm_num))
    have ht := hn.initial_duo_price hs
    have hr : 0 < H₀ := by linarith only [hn.2.1]
    linarith only [ht,show 0 ≤ σ/(H₀)^39 by positivity]
  have hx := undo_pair hp.le hu hk h₀ he

  have heq : Cubic.Feed.transverse law₀ V k l =
      angular (fun i => Cubic.Feed.marked law₀ V i l) k := by
    unfold Cubic.Feed.transverse angular
    ring
  rw [heq]
  refine hx.trans ?_
  rw [show 2*(2048*(s*(σ/(H₀)^39)) + 2*(8*s)*(σ/(H₀)^39)) = 4128*(σ/(H₀)^39)*s by ring]
  have hw : s ≤ Cubic.weight s l := (shade_weight hp.le l).trans
    (mul_le_of_le_one_left (Cubic.weight_pos hp l).le (shade_le hp.le l))
  exact mul_le_mul (hn.last_rate hs hy) hw hp.le
    (by unfold Cubic.Feed.endSlope; positivity)

end Room
end Gauge
end Critical.Shield.Method.Vary
