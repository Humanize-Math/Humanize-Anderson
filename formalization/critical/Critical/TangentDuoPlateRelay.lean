import Critical.TangentDuoPlateCharge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateRelayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance plateRelayVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shot Shot.Thermal
local notation "UV" => UnitTorusL2
variable {i n k o l j : ℕ} {t η ε κ D D' κ' U Z F a : ℝ} {z : ℕ → Ω} {x : UnitTorus}
  {v : Input} {V : ℕ → Op}
local notation "t₀" => s.grid.t (i+1)
local notation "r₀" => A^2*Real.exp t

def pressure (m : Method q.setup) (g : LegRule q) (L : ℝ) :=
  (Real.exp g.κ*g.L)^2+3*g.L^2 +
  2*L^2*q.setup.M*q.setup.loss.K*responseGain m*(Real.exp (256*g.κ)+4) + 2*L^2

def exponent (o n : ℕ) := (o+2)*(6*n+7)+3*o+3

private theorem shot_pair_price {B₁ J : ℝ} (g : LegRule q)
    (hB : 0 < B₁) (hA : 0 < A) (hF : 0 ≤ J) (hZ : 0 ≤ Z)
    (hg : η ≤ g.γ*A) (hh : F = (B₁^2)⁻¹*J) :
    pulsePrice (A^o*B₁) B₁ g.L A g.κ*J + pulseLoss (A^o*B₁) B₁ g.L A g.γ*Z ≤
      ((Real.exp g.κ*g.L)^2+3*g.L^2)* A^(3*o+2)*(F+Real.exp (-η*A)*Z) := by
  have he : Real.exp (-(g.γ*A^2)) ≤ Real.exp (-η*A) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hg hA.le])
  have he' : 0 ≤ F := by rw [hh];positivity
  have hc : pulsePrice (A^o*B₁) B₁ g.L A g.κ*J =
      (Real.exp g.κ*g.L)^2 * A^(3*o+2)*F := by
    rw [hh,pulsePrice,pow_add,Nat.mul_comm 3 o,pow_mul]
    field_simp
    ring
  have hu : pulseLoss (A^o*B₁) B₁ g.L A g.γ =
      3*g.L^2 * A^(3*o+2)*Real.exp (-(g.γ*A^2)) := by
    rw [pulseLoss,pow_add,Nat.mul_comm 3 o,pow_mul]
    field_simp
    ring
  rw [hc,hu]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3*g.L^2*A^(3*o+2))) hZ)).trans ?_
  linarith only [show 0 ≤ (Real.exp g.κ*g.L)^2 * A^(3*o+2)*(Real.exp (-η*A)*Z) by positivity,
    show 0 ≤ 3*g.L^2*A^(3*o+2)*F by positivity]

private theorem sensor_power (g : LegRule q) (ha : 0 ≤ a)
    (hZ : 0 ≤ Z) (hF : 0 ≤ F) (hA : 1 ≤ A) :
    2*L^2*(q.setup.M*A^o*((q.setup.loss.K*A)*(responseGain m *
      (a*sensor A η (Real.exp (256*g.κ)) Z F o n)))) ≤
      a*(2*L^2*q.setup.M*q.setup.loss.K*responseGain m*(Real.exp (256*g.κ)+4)*
        A^((o+2)*(6*n+7)+2*o+1)*(F+Real.exp (-η*A)*Z)) := by
  have ha₁ := zero_lt_one.trans_le hA
  have hm := q.setup.nonneg
  have hk := q.setup.loss.pos
  have hr := responseGain_nonneg m
  have hu : Real.exp (-η*A)*(4*Z) ≤ A^o * 4 * (Real.exp (-η*A)*Z) := by
    rw [mul_assoc (A^o),mul_left_comm _ (4:ℝ) Z]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hA)
  have h₁ : sensor A η (Real.exp (256*g.κ)) Z F o n ≤
      (A^(o+2))^(6*n+7) * (A^o * (Real.exp (256*g.κ)+4)*(F+Real.exp (-η*A)*Z)) := by
    refine mul_le_mul_of_nonneg_left ((add_le_add le_rfl hu).trans ?_) (by positivity)
    linarith only [show 0 ≤ A^o*(Real.exp (256*g.κ))*(Real.exp (-η*A)*Z) by positivity,
      show 0 ≤ A^o*4*F by positivity]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ ha) hr)
      (by positivity : 0 ≤ q.setup.loss.K*A)) (by positivity : 0 ≤ q.setup.M*A^o))
      (by positivity : 0 ≤ 2*L^2)).trans_eq ?_
  rw [pow_add A ((o+2)*(6*n+7)+2*o) 1,pow_one,pow_add A ((o+2)*(6*n+7)) (2*o),pow_mul A (o+2),
    Nat.mul_comm 2 o,pow_mul]
  ring

private theorem pressure_price {γ B₁ J Δ : ℝ} (hA : 1 ≤ A)
    (g : LegRule q) (hB : 0 < B₁) (hg : η ≤ g.γ*A) (hγ : η ≤ γ*A) (ha : 0 ≤ a)
    (hF : 0 ≤ J) (hZ : 0 ≤ Z) (hh : F = (B₁^2)⁻¹*J) (hΔ : Δ ≤ 2*(a*Z))
    (hprice : pressure m g L ≤ A) :
    a*(pulsePrice (A^o*B₁) B₁ g.L A g.κ*J + pulseLoss (A^o*B₁) B₁ g.L A g.γ*Z) +
      (2*L^2*(q.setup.M*A^o*((q.setup.loss.K*A)*(responseGain m *
        (a*sensor A η (Real.exp (256*g.κ)) Z F o n)))) + L^2*Real.exp (-(γ*A^2))*Δ) ≤
      a*(A^(exponent o n)*(F+Real.exp (-η*A)*Z)) := by
  have h₁ := zero_lt_one.trans_le hA
  have hf : 0 ≤ F := by rw [hh];positivity
  have h₂ : Real.exp (-(γ*A^2)) ≤ Real.exp (-η*A) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hγ h₁.le])
  have h₃ : L^2*Real.exp (-(γ*A^2))*Δ ≤ a*(2*L^2*(F+Real.exp (-η*A)*Z)) := by
    refine (mul_le_mul_of_nonneg_left hΔ (by positivity : 0 ≤ L^2*Real.exp (-(γ*A^2)))).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (sq_nonneg L))
      (by positivity : 0 ≤ 2*(a*Z))).trans ?_
    linarith only [show 0 ≤ a * (2*L^2*F) by positivity]
  let d := (o+2)*(6*n+7)+3*o+2
  have h₄ : pressure m g L * A^d ≤ A^(exponent o n) :=
    (mul_le_mul_of_nonneg_right hprice (by positivity : 0 ≤ A^d)).trans_eq (pow_succ' A d).symm
  have hm := q.setup.nonneg
  have hk := q.setup.loss.pos
  have hr := responseGain_nonneg m
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (shot_pair_price (o:=o) g hB h₁ hF hZ hg hh) ha)
    (add_le_add (sensor_power g ha hZ hf hA) h₃)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ F+Real.exp (-η*A)*Z)) ha)
  rw [←mul_add,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ha
  unfold pressure
  rw [add_mul _ (2*L^2) (A^d),add_mul _ _ (A^d),add_mul _ _ (F+_),add_mul _ _ (F+_),add_assoc _ _ (2*L^2*A^d*(F+Real.exp (-η*A)*Z))]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by unfold d;omega)) (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by unfold d;omega)) (by positivity)) (by positivity)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)) (by positivity)


/-- Simultaneous relay for both slots of a cell. The same density is
charged for every intermediate sensor and for the direct return. -/
theorem View.restart
    (hi : i < j) (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (hrel : Real.exp t^2 ≤ A^o * (t₀)) (hsep : 4*(t₀) ≤ Real.exp t^2)
    (hsl : Alarm.Thermal.Slender t) (hwide : r₀ ≤ 1)
    (he : 0 ≤ ε) (hu : 0 ≤ U) (hp : FrozenWindow s o n U K η C ε D' κ' l)
    (hh : j ≤ k) (hface : h.frozenFace (hi.trans hj) = h.contact (hi.trans hj).le (s.grid.arc_right i))
    (hmask : ∀ g < s.grid.k, ∀ z, h.mask g z = h.frozenMask g z)
    (ha : 0 < a) {γ L : ℝ} (hL : 0 < L) (hγ : 0 < γ) (g : LegRule q)
    (h₁ : η ≤ g.γ*A) (h₂ : η ≤ γ*A) (h₃ : pressure m g L ≤ A)
    {S : Set (ℕ → Ω)} {a₁ a₂ : ℝ} (v : Input) (V : (ℕ → Ω) → ℕ → Op)
    (hv : View P (h.contact (hi.trans hj).le (s.grid.arc_right i))
      (fun z => Shot.sandwich (h.contact (hi.trans hj).le (s.grid.arc_right i)) z v.2.1 (V z i))
      S a a₁ a₂) :
    let b := h.contact (hi.trans hj).le (s.grid.arc_right i)
    let d := h.contact hj.le ht
    ∀ᵐ z ∂ν₀, z ∈ S →
      Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n o A →
      h.FrozenFollows z v (V z) i j →
      (∀ y : UnitTorus, WarmLeg d z y A L γ) →
      ∀ Z : ℝ, ‖Shot.sandwich b z v.2.1 (V z i)‖ ≤ a*Z →
      ‖Trajectory.Body.kinetic v.2.1‖ ≤ a*Z →
      (∀ u ≤ s.grid.k, ‖V z u‖ ≤ a*Z) →
      ∀ (x : UnitTorus), h.FrozenVacant z x (300*(r₀)) ((t₀)/8) i j →
      ∀ p : PT, dist p.1 x ≤ r₀ → dist p.2 x ≤ r₀ →
      ‖Reading.report d.positive (Shot.sandwich d z v.2.1 (V z j)) p‖ ≤
        a*(A^(exponent o n)*(hv.density x (r₀) g.κ z + Real.exp (-η*A)*Z)) := by
  let b := h.contact (hi.trans hj).le (s.grid.arc_right i)
  let d := h.contact hj.le ht
  have hb : b.S = (t₀) := by
    change RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1))) = _
    rw [RealAxis.HeatSymbol.time,neg_neg,Mesh.logPoint,min_eq_left (hi.trans hj),
      Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),Real.sq_sqrt (s.grid.pos _).le]
  have hd : d.S = Real.exp t^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hA := s.pos
  have hr : 0 < (r₀) := by positivity
  have hright : d.S ≤ A^o*b.S := by rwa [hd,hb]
  have hleft : 4*b.S ≤ d.S := by rwa [hd,hb]
  have hbase := hv.relay (A:=A) ha v.2.1 (fun z => V z i) (fun _ => rfl) d
    (fun z => V z j) (d.principal.trans b.principal.symm) hright (L:=g.L) hr hwide g.hκ g.hγ.le
  filter_upwards [hbase,hv.sum_eq ha,hv.compact_cost ha] with z hmain hsum hec
  intro hz hcloud hV hw Z hT hK hbound x hx p hp₁ hp₂
  have hZ : 0 ≤ Z := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hT) ha
  have hJ : 0 ≤ hv.sum x (r₀) g.κ z := by
    rw [hsum hz]
    have hpos := b.positive
    change 0 ≤ (b.S^3/a)*Real.sqrt _
    positivity
  have hF : 0 ≤ hv.density x (r₀) g.κ z := mul_nonneg (by positivity) hJ
  have hΔ : ‖V z j - V z i‖ ≤ 2*(a*Z) :=
    (norm_sub_le _ _).trans ((add_le_add (hbound _ hj.le) (hbound _ (hi.trans hj).le)).trans_eq
      (two_mul _).symm)
  have hT' : b.S * ‖Shot.sandwich b z v.2.1 (V z i)‖ ≤ a*Z :=
    (mul_le_of_le_one_left (norm_nonneg _)
      (h.observation_time (hi.trans hj).le (s.grid.arc_right i))).trans hT
  refine (hmain hz Z hT' x p hp₁ hp₂ ?_).trans ?_
  · intro y hy
    refine g.solve h hi.le hj.le (s.grid.arc_right i) ht (by linarith only [s.large])
      hsl hwide hleft z y ?_
    have hxy : dist y x ≤ r₀ := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with rfl|rfl
      · exact hp₁
      · exact hp₂
    intro m' hm' hc y' hy'
    rw [hmask _ ((Finset.mem_Ico.mp hm').2.trans hj)]
    have hk : 2*(b.S/16) = (t₀)/8 := by rw [hb]; ring
    change _ < 2*(b.S/16) at hc
    rw [hk] at hc
    exact hx _ hm' hc y' (by linarith only [dist_triangle y' y x,hy',hxy,hr])
  have hg := responseGain_nonneg m
  have hY : 0 ≤ responseGain m * (a*sensor A η (Real.exp (256*g.κ)) Z
      (hv.density x (r₀) g.κ z) o n) := by unfold sensor; positivity
  have hlast := jump_price hi hj ht hrel hV hY hL hγ hw p hp₂
    (fun u hu' y hy => sensor_price (κ:=g.κ) hi hj ht hrel he hu hp hh hcloud hx hV hface
      ha hZ hF hK hbound u hu' y hy hT (fun hR hdist hu₀ => hec hz hr g.hκ hR hdist hu₀))
  exact (add_le_add le_rfl hlast).trans (pressure_price (by linarith only [s.large])
    g b.positive h₁ h₂ ha.le hJ hZ rfl hΔ h₃)

end PlatePulse
end Gauge
end Critical.Shield.Method.Vary

