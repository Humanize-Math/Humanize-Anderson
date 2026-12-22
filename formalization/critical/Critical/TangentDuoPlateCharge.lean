import Critical.TangentDuoPlateVacant
import Critical.TangentSlotPulseNarrow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace PlatePulse
open Tangent.Match TwoLoop.Return.Difference Shot.Backheat Room Even Even.Pieces Board
open scoped ENNReal
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))
local instance plateChargeVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shot Shot.Thermal
local notation "UV" => UnitTorusL2
variable {i n k o l j : ℕ} {t η ε κ D D' κ' U Z F a : ℝ} {z : ℕ → Ω} {x : UnitTorus}
  {v : Input} {V : ℕ → Op}
local notation "t₀" => s.grid.t (i+1)
local notation "r₀" => A^2*Real.exp t

/-- Price for one sensor after a clear interval. The first term depends
only on the old thermal energy. -/
def sensor (A η D Z F : ℝ) (o n : ℕ) :=
  (A^(o+2))^(6*n+7)*(A^o*D*F + Real.exp (-η*A)*(4*Z))

private theorem earlier_scale (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    {g : ℕ} (hg : g < j) : s.grid.t (g+1) ≤ Real.exp t^2 := by
  have hh := (s.grid.onArc hj ht).before
  change s.grid.t j ≤ RealAxis.HeatSymbol.time (-t) at hh
  rw [RealAxis.HeatSymbol.time,neg_neg] at hh
  exact (s.grid.increasing hg hj).trans hh

private theorem earlier_vacancy
    (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (hv : h.FrozenVacant z x (300*(r₀)) ((t₀)/8) i j)
    {g : ℕ} (hg : g < j) {y : UnitTorus} (hy : dist y x ≤ 8*(r₀)) :
    h.FrozenVacant z y (A^2*Real.sqrt (s.grid.t (g+1))) ((t₀)/8) i g := by
  intro u hu hu' p h₁
  refine hv u (Finset.Ico_subset_Ico le_rfl hg.le hu) hu' p ?_
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, earlier_scale hj ht hg⟩) (sq_nonneg A)
  linarith only [dist_triangle p y x,h₁,h₂,hy,mul_nonneg (sq_nonneg A) (Real.exp_pos t).le]

private theorem earlier_quiet
    (hv : h.FrozenVacant z x (300*(r₀)) ((t₀)/8) i j)
    {g : ℕ} (hg : g ∈ Finset.Ico i j) {y : UnitTorus} (hy : dist y x ≤ 4*(r₀))
    (h₁ : s.grid.t (g+1) < A*(t₀)) : h.frozenRate g z v (V g) y = 0 := by
  have hh : A ≤ (⌊A⌋₊:ℝ)+1 := (Nat.lt_floor_add_one A).le
  have ha : 8*A ≤ (⌊A⌋₊:ℝ)^2 := by
    nlinarith only [hh,s.large,sq_nonneg ((⌊A⌋₊:ℝ)-16)]
  refine h.frozen_inactive g z v (V g) y (hv g hg
    ((div_lt_iff₀' (sq_pos_of_pos s.rolling_good.2.1.1)).mpr ?_) y ?_)
  · linarith only [h₁,mul_le_mul_of_nonneg_right ha (s.grid.pos (i+1)).le]
  linarith only [hy,mul_nonneg (sq_nonneg A) (Real.exp_pos t).le,
    Real.sqrt_nonneg (s.grid.t (g+1))]

private theorem earlier_compact {B₀ : Contact (ℕ → Ω) β} {T : Op}
    (hS : B₀.S = (t₀))
    (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j) (ha : 0 < a)
    (hrel : Real.exp t^2 ≤ A^o * (t₀))
    (hF : 0 ≤ F) (hy : ∀ {y : UnitTorus} {R u : ℝ},
      0 < R → dist y x + 4*R ≤ 128*(r₀) → 0 ≤ u →
      u*Real.sqrt (localEnergy (Shot.warm_pos B₀.positive) T y R) ≤
        a*((u/B₀.S)*Real.exp (2*128*κ)*F))
    {g : ℕ} (hg : g < j) {y : UnitTorus} (hxy : dist y x ≤ 8*(r₀)) :
    s.grid.t (g+1)*Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1))) T y
      (24*(A^2*Real.sqrt (s.grid.t (g+1))))) ≤ a*(A^o*Real.exp (256*κ)*F) := by
  have hp := s.pos
  have ht₀ := s.grid.pos (g+1)
  have he := earlier_scale hj ht hg
  have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,he⟩) (sq_nonneg A)
  have he' : dist y x + 4*(24*(A^2*Real.sqrt (s.grid.t (g+1)))) ≤ 128*(r₀) := by
    linarith only [h₁,hxy,mul_nonneg (sq_nonneg A) (Real.exp_pos t).le]
  have h₂ := hy (by positivity) he' ht₀.le
  rw [show (2:ℝ)*128 = 256 by norm_num] at h₂
  have hT : s.grid.t (g+1)/B₀.S ≤ A^o :=
    (div_le_iff₀ B₀.positive).mpr (he.trans (hrel.trans_eq (by rw [hS])))
  have he'' := h₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le) hF) ha.le)
  exact (show ∀ u : ℝ, ∀ h : 0 < u, B₀.S = u →
      s.grid.t (g+1)*Real.sqrt (localEnergy (warm_pos h) T y
        (24*(A^2*Real.sqrt (s.grid.t (g+1))))) ≤ a*(A^o*Real.exp (256*κ)*F)
      from by rintro _ _ rfl; exact he'') _ (s.grid.pos _) hS

theorem sensor_price
    (hi : i < j) (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (hrel : Real.exp t^2 ≤ A^o * (t₀))
    (he : 0 ≤ ε) (hu : 0 ≤ U) (hp : FrozenWindow s o n U K η C ε D' κ' l)
    (hh : j ≤ k) (hc : Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n o A)
    (hv : h.FrozenVacant z x (300*(r₀)) ((t₀)/8) i j)
    (hV : h.FrozenFollows z v V i j)
    (hface : h.frozenFace (hi.trans hj) = h.contact (hi.trans hj).le (s.grid.arc_right i))
    (ha : 0 < a) (hZ : 0 ≤ Z) (hF : 0 ≤ F)
    (hK : ‖Trajectory.Body.kinetic v.2.1‖ ≤ a*Z)
    (hbound : ∀ g ≤ s.grid.k, ‖V g‖ ≤ a*Z)
    (g : ℕ) (hg : g ∈ Finset.Ico i j) (y : UnitTorus) (hxy : dist y x ≤ 4*(r₀)) :
    let b := h.contact (hi.trans hj).le (s.grid.arc_right i)
    let T := sandwich b z v.2.1 (V i)
    ‖T‖ ≤ a*Z →
    (∀ {y : UnitTorus} {R u : ℝ},
      0 < R → dist y x + 4*R ≤ 128*(r₀) → 0 ≤ u →
      u*Real.sqrt (localEnergy (Shot.warm_pos b.positive) T y R) ≤
        a*((u/b.S)*Real.exp (2*128*κ)*F)) →
    |h.frozenRate g z v (V g) y| ≤
      responseGain m * (a*sensor A η (Real.exp (256*κ)) Z F o n) := by
  intro b T hT hlocal
  have ha' := s.pos
  have hm : 0 ≤ a*sensor A η (Real.exp (256*κ)) Z F o n := by unfold sensor; positivity
  rcases lt_or_ge (s.grid.t (g+1)) (A*(t₀)) with h₁|h₁
  · rw [earlier_quiet hv hg hxy h₁,abs_zero]
    exact mul_nonneg (responseGain_nonneg _) hm
  have hgl := (Finset.mem_Ico.mp hg).2
  have hlo : i < g := by
    by_contra! hle
    have hu := s.grid.increasing (Nat.succ_le_succ hle) (hi.trans hj)
    exact not_lt.mpr (h₁.trans hu)
      (lt_mul_of_one_lt_left (s.grid.pos _) (by linarith only [s.large]))
  have hS : b.S = (t₀) := by
    change RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1))) = _
    rw [RealAxis.HeatSymbol.time,neg_neg,Mesh.logPoint,min_eq_left (hi.trans hj),
      Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),Real.sq_sqrt (s.grid.pos _).le]
  refine h.frozen_local_sensor z _ _ hm y fun p hh' => ?_
  have he' := earlier_scale hj.le ht hgl
  have hh₁ : dist p x ≤ 8*(r₀) := by
    have hl := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,he'⟩
    have h₂ : Real.exp t ≤ r₀ :=
      le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith only [s.large]))
    linarith only [dist_triangle p y x,hxy,hh',hl,h₂,Real.exp_pos t]
  have hs := h.frozen_cascade (hgl.trans hj) hlo z v V he hu hp (hgl.le.trans hh)
    h₁ (he'.trans hrel) hc p (earlier_vacancy hj.le ht hv hgl hh₁)
    (fun g hg => hV g (Finset.Ico_subset_Ico le_rfl hgl.le hg))
    (fun g hg => hbound _ ((Finset.mem_Icc.mp hg).2.trans (hgl.trans hj).le))
  dsimp only at hs
  rw [hface] at hs
  refine hs.trans ?_
  change _ ≤ a*sensor A η (Real.exp (256*κ)) Z F o n
  unfold sensor
  rw [mul_left_comm a, mul_add a, mul_left_comm a (Real.exp (-η*A))]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (earlier_compact hS hj.le ht ha hrel hF hlocal hgl hh₁) ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (by change ‖Trajectory.Body.kinetic v.2.1‖ + ‖T‖ + 2*(a*Z) ≤ _; linarith only [hK,hT]) (Real.exp_pos _).le

/-- Telescoping the stage derivatives costs at most one factor of
the count of physical insertion times. The distant part is paid once. -/
theorem jump_price (hi : i < j) (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (hrel : Real.exp t^2 ≤ A^o * (t₀)) (hV : h.FrozenFollows z v V i j)
    {Y L γ : ℝ} (hY : 0 ≤ Y) (hL : 0 < L) (hγ : 0 < γ)
    (hw : ∀ p : UnitTorus, WarmLeg (h.contact hj.le ht) z p A L γ)
    (p : PT) (hx : dist p.2 x ≤ r₀)
    (hQ : ∀ g ∈ Finset.Ico i j, ∀ y, dist y x ≤ 4*(r₀) →
      |h.frozenRate g z v (V g) y| ≤ Y) :
    ‖Reading.jump (h.contact hj.le ht) z (V j - V i) p‖ ≤
      2*L^2*(q.setup.M*A^o*((q.setup.loss.K*A)*Y)) +
        L^2*Real.exp (-(γ*A^2))*‖V j-V i‖ := by
  let Q := fun g => h.frozenRate g z v (V g)
  let a := h.contact hj.le ht
  have ha := a.positive
  have hS : a.S = Real.exp t^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have h₀ := s.pos
  have h₁ := q.setup.nonneg
  have h₂ := q.setup.loss.pos
  have hn : 0 ≤ q.setup.M*A^o*((q.setup.loss.K*A)*Y) := by positivity
  have he := pulse_estimate a z p (fun _ => V i) (fun _ => V j) hL hγ hn
    (h.observation_time hj.le ht) (hw p.1) (hw p.2)
  rw [pulse_jump a z p (fun _ => V i) (fun _ => V j),
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ha.le 3),
    mul_comm,←le_div_iff₀ (pow_pos ha 3)]
  refine he ?_
  intro u hu
  have heq : V j - V i = ∑ g ∈ Finset.Ico i j, s.update g (Q g) := by
    rw [←Finset.sum_Ico_sub V hi.le]
    refine Finset.sum_congr rfl fun g hg => ?_
    dsimp only
    rw [hV g hg,add_sub_cancel_left]
  rw [heq,ContinuousLinearMap.sum_apply]
  have hsum : ∑ _g ∈ Finset.Ico i j, Y ≤ (q.setup.loss.K*A)*Y := by
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (show j-i ≤ s.grid.k by omega)).trans s.grid.count) hY
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ q.setup.M*A^o)) ha.le)
      (norm_nonneg (u:UV))))
  rw [mul_div_right_comm,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun g hg => ?_
  have hgl := (Finset.mem_Ico.mp hg).2
  have ht' := s.grid.increasing (Nat.succ_le_succ (Finset.mem_Ico.mp hg).1)
    (hgl.trans hj)
  have hc : priceAt s g ≤ q.setup.M*A^o / a.S := by
    rw [priceAt,div_le_div_iff₀ (s.grid.pos _) ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hS.le.trans (hrel.trans
      (mul_le_mul_of_nonneg_left ht' (by positivity)))) h₁
  refine (applied_update g (Q g) hY u hu ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hY) (norm_nonneg _))
  intro y hy
  refine hQ g hg y ?_
  rw [hS,Real.sqrt_sq (Real.exp_pos _).le] at hy
  have hsr := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,earlier_scale hj.le ht hgl⟩
  have h₃ : Real.exp t ≤ r₀ :=
    le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith only [s.large]))
  linarith only [dist_triangle y p.2 x,hx,hy,hsr,h₃,Real.exp_pos t]

end PlatePulse
end Gauge
end Critical.Shield.Method.Vary

