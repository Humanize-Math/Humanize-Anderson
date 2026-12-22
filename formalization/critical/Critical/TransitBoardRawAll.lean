import Critical.TransitBoardRawPoint

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardRawAllFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 870000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}


variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
local notation "cost₀" => naturalSize (j+1) w y
local notation "w₀" => levelInput j w y f t
local notation "v₀" => Prod.fst (Prod.snd (levelVelocity j w y f t))
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : g.Room (levelInput j w y f t)}

variable {C : ℝ}

open Tangent.Radii
open Tangent.Cylindrical.Local.Lattice


def RawJumpRates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) : Prop :=
  ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ S in atTop, ∀ᶠ A in atTop, RawJumpAt W φ m B J R θ S A

private theorem raw_decay :
    ∀ᶠ A : ℝ in atTop, 12*A ≤ Real.exp (5*A) ∧ A^(1/50:ℝ) ≤ A/4 := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ)<49/50)
  filter_upwards [ht.eventually (eventually_ge_atTop (4:ℝ)),
    eventually_ge_atTop (1:ℝ)] with A ht ha
  have hp := zero_lt_one.trans_le ha
  constructor
  · have hh := pow_le_pow_left₀ (show 0 ≤ 5*A/2+1 by positivity)
      (Real.add_one_le_exp (5*A/2)) 2
    rw [sq (Real.exp _),← Real.exp_add,show 5*A/2+5*A/2 = 5*A by ring] at hh
    nlinarith only [hh,ha,mul_le_mul_of_nonneg_right ha hp.le]
  · have hh := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hp.le (1/50:ℝ))
    rw [← Real.rpow_add hp,show (1/50:ℝ)+49/50 = 1 by norm_num,Real.rpow_one] at hh
    linarith only [hh]

theorem raw_tests {κ : ℝ} (hb : β/2 ≤ 1/100000000) (hR : 0 ≤ R)
    (ht : Board.RawTrialRates W φ m.half B (2*R))
    (hj : RawJumpRates W φ m.half B (2*R)) :
    RawTests W φ m B R κ := by
  intro inst hn
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  have hp := half_pos q.beta
  let L := max 1 (768*FlatBoard.rawCost (β/2) R / 1601)
  have hL : 1 ≤ L := le_max_left _ _
  have hc : 768*FlatBoard.rawCost (β/2) R ≤ 1601*L := by
    rw [mul_comm (1601:ℝ)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 1601)).mp (le_max_right _ _)
  let θ : ℝ := 1/5000000000
  have hθ : 0 < θ := by unfold θ; norm_num
  have hs : θ ≤ 1/5000000000 := le_rfl
  have htime : ∀ᶠ n : ℝ in atTop, 1 + Real.log (8*(2+1+B+1))/2 ≤ (β/2)*n/20 := by
    filter_upwards [eventually_ge_atTop ((1+Real.log (8*(2+1+B+1))/2)*20/(β/2))] with n he
    linarith only [(div_le_iff₀ hp).mp he]
  have hrad : ∀ᶠ n : ℝ in atTop, radiusTime (-(β/2)*n) ≤ β/2 := by
    filter_upwards [eventually_ge_atTop ((-Real.log (β/2))/(β/2))] with n hn'
    rw [radiusTime,← Real.exp_nat_mul]
    refine le_trans ?_ (Real.exp_log hp).le
    apply Real.exp_le_exp.mpr
    push_cast
    have hh := (div_le_iff₀ hp).mp hn'
    linarith only [hh,Real.log_nonpos hp.le (by linarith only [hb] : β/2 ≤ 1)]
  have hprice : ∀ᶠ A in atTop, 8000000*(β/2) < 3*κ → ∀ {U v a D}, 0 ≤ U →
      U ≤ Real.exp (-(3*κ)*A) → NaturalBudget A (3202*L) U v a D →
      |v| ≤ Real.exp (8*A) ∧ D ≤ Real.exp (-(8000000*(β/2))*A) := by
    by_cases hκ : 8000000*(β/2) < 3*κ
    · filter_upwards [natural_limit hp hκ (show 1 ≤ 3202*L by linarith only [hL])] with A ha _
      exact ha
    filter_upwards with A ha
    exact (hκ ha).elim
  unfold Board.RawTrialRates at ht
  unfold RawJumpRates at hj
  apply Eventually.frequently
  filter_upwards with T
  apply Eventually.frequently
  filter_upwards [ht,hj,eventually_gt_atTop (1024:ℝ)] with J ht hj hJ
  intro D hD
  obtain ⟨K,hK,hstart⟩ := first_stationary W φ m.half B (J/2) hb
  obtain ⟨M,ht,hM⟩ := ((ht θ hθ hs).and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨S,ht,hj,hS⟩ := (ht.and ((hj θ hθ hs).and (eventually_gt_atTop (0:ℝ)))).exists
  have hgr := Board.paired_grids (W:=W) (φ:=φ) (m:=m.half) (B:=B) hb hθ
    (hs.trans (by norm_num)) hM hS
  have htr := FlatBoard.raw_transport W φ m.half B
  refine ⟨4*1601*L,by linarith only [hL],?_⟩
  filter_upwards [hh.eventually (Link.sufficient D T),hh.eventually (eventually_ge_atTop (128*D)),
    hh.eventually (eventually_ge_atTop (256:ℝ)),hh.eventually (large_tests W φ m.half B hb),
    hh.eventually raw_decay,hh.eventually hstart,hh.eventually htime,hh.eventually hrad,
    hh.eventually hgr,hh.eventually ht,hh.eventually hj,hh.eventually htr,hh.eventually hprice,
    hh.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))),
    hh.eventually (Tangent.Origin.grows.eventually (eventually_ge_atTop D))]
    with j hw hm ha hl he hstart htime hrad hgr ht hj htr hprice hlog hk
  intro w y hend hfast g x a c hpath
  filter_upwards with t hi hpt hf
  have hD' : D/scale (j+1) ≤ 1/128 :=
    (div_le_iff₀ (scale_pos _)).mpr (by linarith only [hm])
  have hlarge := hl _ ⟨le_rfl,by linarith only [ha]⟩ g
  obtain ⟨d,p,hd,hp,hfil,hmend⟩ := hgr le_rfl (by linarith only [ha]) hf.around
  have hx := hpath.safe t (Ioo_subset_Icc_self hi)
  have hg := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1) (Real.sqrt_nonneg _)
  exact FlatBoard.raw_point p hi hend hw hD' hfast (by linarith only [ha]) hlog hL hg hprice htr
    (FlatBoard.raw_feedback d p hd hp hfil hmend hpath hi hend hw hD' hlarge hrad hpt hf hR hJ
      hL hc ha he.1 he.2 hlog hk hstart htime hj ht)

end Gauge
end Critical.Shield.Method.Vary
