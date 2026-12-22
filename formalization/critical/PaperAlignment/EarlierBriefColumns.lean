import PaperAlignment.EarlierBriefDriftRaw
import PaperAlignment.EarlierNearRecords
import Critical.AnnulusFreeGradientTwinTape
/-! Raw common-input estimates and two-sample column prices for a short observation heat time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefMatchedTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar

/-- Exponential dependence on the agreement radius, including the
changes of every earlier decision for the two inputs. -/
theorem brief_matched_columns {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R : ℝ}, D*Real.exp t ≤ R →
      ∀ {z z' : ℕ → Ω}, matchOn j (m.restoredTape W φ h.data.i s.grid j z)
        (m.restoredTape W φ h.data.i s.grid j z') x R →
      let a := h.contact hj.le ht
      ∀ {τ : ℝ} (hτ : 0 < τ), τ = σ*a.S →
        ‖a.G z (physicalHeatVector hτ x) - a.G z' (physicalHeatVector hτ x)‖ ≤
          C*Real.exp (-(γ*(R/Real.exp t))) := by
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B hp
  obtain ⟨D,hD,hh⟩ := form_budget q.setup hM hθ
  obtain ⟨C,γ,hC,hγ,hf⟩ := brief_drift_columns hσ hσ' q
  let L := Cascade.cost q.setup M 1
  have hL : 0 < L := Cascade.cost_pos q.setup hM zero_lt_one
  refine ⟨D,C*(1+L),min γ (θ/4),hD,by positivity,by positivity,?_⟩
  filter_upwards [hm] with A ha s w h j hj t ht hs x R hR z z' hx a τ hτ he
  have hr := Real.exp_pos t
  have hR' : 0 < R := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have hl := (s.grid.onArc hj.le ht).before
  change s.grid.t j ≤ time (-t) at hl
  rw [time,neg_neg] at hl
  have ht' := ht.2
  rw [Mesh.logPoint,min_eq_left hj] at ht'
  have hu : (Real.exp t)^2 ≤ s.grid.t (j+1) := by
    have hu := Real.exp_le_exp.mpr ht'
    rw [Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at hu
    exact (Real.le_sqrt hr.le (s.grid.pos _).le).mp hu
  obtain ⟨h₁,h₂⟩ := hh s.grid hj hr hl hR
  let e := L*Real.exp (-(θ/4*(R/Real.exp t)))
  have hb (u : UnitTorusDomain) (hu' : Screen.Supported u (testing (R/5) x)) :
      (Real.exp t)^2*‖s.potentialAt j w z (u:H)-s.potentialAt j w z' (u:H)‖ ≤ e*‖(u:H)‖ := by
    have hu'' : Screen.Supported u (testing (R/4) x) :=
      hu'.mono fun _ hv hc => hv (fun hv' => hc
        (Metric.closedBall_subset_closedBall (by linarith only [hR'] : R/5 ≤ R/4) hv'))
    refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
    exact ((ha h hj).potential hj hM hx h₁ hu'').trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have h₃ : dist x x ≤ R/240 := by rw [dist_self]; positivity
  have h₄ : 0 ≤ e := by unfold e;positivity
  refine (hf h hj.le ht hs hR'.le h₃ h₄ hb hτ he).trans ?_
  rw [mul_assoc C,add_mul,one_mul]
  have hs' : 0 ≤ R / Real.exp t := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs')))
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs')))
      hL.le)) hC.le

end Room
end Gauge
end Critical.Shield.Method.Vary


end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance briefPairFeeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)
local notation "r₀" => Real.sqrt (s.grid.t (i+1))

open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

open Tangent.Cylindrical Tangent.Cylindrical.Channel Tangent.Cylindrical.Local Metric
variable {n : ℕ} {R L : ℝ}

variable {G : ℝ}

variable {ε Y : ℝ} {p : UnitTorus × UnitTorus}

open Tangent Shot
open private sandwiched_inner from Critical.AnnulusFreeGradientDifference
variable {σ : ℝ} (hσ : 0 < σ)
def briefMotionColumn (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) :=
  column a z (mul_pos hσ a.positive) x

theorem brief_motion_jump_eq (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : UnitTorusOperator)
    (p : UnitTorus × UnitTorus) :
    Reading.shortJump a hσ z T p = ((a.S^3:ℝ):ℂ) * physicalHeatSmoothedKernel
      (mul_pos hσ a.positive) (sandwiched a z T) p := by
  rw [sandwiched_inner,Reading.shortJump,div_eq_mul_inv,Complex.ofReal_mul,mul_assoc]
  rfl

structure BriefMotionColumns (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (κ r G N : ℝ) : Prop where
  high : ∀ x, ScaledEighth (briefMotionColumn hσ a z x) x (4*κ) r G
  higher : ∀ x, ScaledSixteenth (briefMotionColumn hσ a z x) x 0 r N
  tail : ∀ x, ‖weightedColumn (16*κ) r x (briefMotionColumn hσ a z x)‖ ≤ N

open Shot
theorem brief_paired_motion_price (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hG : 1 ≤ G)
    (hn : 2 ≤ N) (hm : N ≤ U) (hε : Real.exp (-(κ/8)*(R/r)) ≤ 1/U^12)
    (hz : h.EnergyBound (coord n) k (w.2.1.2.1*G) z)
    (hz' : h.EnergyBound (coord n) k (w.2.1.2.1*G) z')
    (h₁ : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (h₂ : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) C)
    (hu₁ : h.Expresses (coord n) k z) (hu₂ : h.Expresses (coord n) k z')
    (hcol : BriefMotionColumns hσ a z κ r G N) (hcol' : BriefMotionColumns hσ a z' κ r G N)
    (hx : ∀ x ∈ ({p.1,p.2} : Set UnitTorus),
      ‖briefMotionColumn hσ a z x-briefMotionColumn hσ a z' x‖ ≤ 1/U^220)
    {d : Directions n} (hd : h.gradientNearby n k z z' d p.2 ((1/U^12)*(w.2.1.2.1*G)) R)
    (hp : columnAllowanceWide q.setup (by positivity : 0 < κ/8) C G G 0 ≤ G^3) :
    ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z d) p -
      Reading.shortJump a hσ z' (h.jointRate (coord n) k z' d) p‖ ≤
      5*(1/U^12)*(w.2.1.2.1*G^3)*‖d‖ := by
  have hN : 0 ≤ N := by linarith only [hn]
  have hU : 0 < U := by linarith only [hm,hn]
  have hnn := zero_le_one.trans hG
  have hk' : 0 < 4*(κ/8) := by positivity
  have h₃ : Real.exp (-(4*(κ/8))*(R/r)) ≤ 1/U^12 := by
    refine le_trans ?_ hε
    have hu : 1 ≤ U^12 := one_le_pow₀ (by linarith only [hn,hm])
    have hv := Real.exp_le_one_iff.mp (hε.trans ((div_le_one (by positivity : 0 < U^12)).mpr hu))
    rw [Real.exp_le_exp]
    linarith only [hv]
  have h₄ (x : UnitTorus) (hx' : x ∈ ({p.1,p.2} : Set UnitTorus)) : HeatedColumn s k
      ((((1/U^12)⁻¹:ℝ):ℂ) • (briefMotionColumn hσ a z x - briefMotionColumn hσ a z' x)) x (4*(κ/8)) r
      (baseMoment hk' r G) (smoothingMoment (4*(κ/8)) r G) := by
    have h₀ := ((hcol.higher x).mono hr hN hm).agreement_unweighted
      ((hcol'.higher x).mono hr hN hm) (hn.trans hm) hr hk.le
      ((hcol.tail x).trans hm) ((hcol'.tail x).trans hm) (hx x hx')
    exact (h₀.relax hr le_rfl zero_le_one hG).heat hj hr ht' hk'
  have hf := dimension_fee_wide q.setup (by positivity : 0 < κ/8) hr hu ha hnn hg hc
    (pow_nonneg hnn 3) hp
  simp only [mul_zero,Real.exp_zero,one_mul] at hf
  let Y := 5*(1/U^12)*(w.2.1.2.1*G^3/r^6)
  obtain ⟨fee⟩ := h.heated_neighbour (a:=a) (ht:=mul_pos hσ a.positive) (p:=p) (Y:=Y) hj hr hu hb hb' hc ht' hk'
    (mul_nonneg hg hnn) h₃ hz hz' h₁ h₂
    (fun x => ((hcol.high x).relax hr (show 4*(κ/8) ≤ 4*κ by linarith only [hk])
      hnn le_rfl).heat hj hr ht' hk')
    (fun x => ((hcol'.high x).relax hr (show 4*(κ/8) ≤ 4*κ by linarith only [hk])
      hnn le_rfl).heat hj hr ht' hk') h₄ hd (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hf (by positivity))
  rw [brief_motion_jump_eq,brief_motion_jump_eq,←mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by have := a.positive; positivity)]
  have he (T U : UnitTorusOperator) : physicalHeatSmoothedKernel
      (mul_pos hσ a.positive) (T-U) p =
      physicalHeatSmoothedKernel (mul_pos hσ a.positive) T p -
      physicalHeatSmoothedKernel (mul_pos hσ a.positive) U p := by
    rw [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]
    rfl
  rw [←he]
  refine (mul_le_mul_of_nonneg_left (fee.diff hu₁ hu₂ hk'.le hr)
    (pow_nonneg a.positive.le 3)).trans_eq ?_
  unfold Y
  rw [ha]
  field_simp
  <;> ring



open Board Channel Shot Spatial.Quartic
structure BriefMotionRecord (h : s.Room w) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (y : MarkSite s t) (l J : ℕ) (z : ℕ → Ω)
    (K γ c C ξ κ N : ℝ) : Prop where
  feedback : h.FeedbackSample y.bound l J z K γ c C ξ κ N
  profile : BriefMotionColumns hσ (h.contact y.bound y.arc) z κ (Real.exp t) (gradientSize N 1) N




end Gauge.Room
end Critical.Shield.Method.Vary
end
