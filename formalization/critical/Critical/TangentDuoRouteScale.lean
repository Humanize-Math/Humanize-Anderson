import Critical.TangentDuoPosted

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPostedBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal


open Cubic.Feed (duoScale)

def flatPropagation (M θ g D W : ℝ) : ℝ :=
  (M^θ)^(1/8:ℝ)*((M^θ)⁻¹*D+|W|/g)

/-- Conditions for adding the deterministic propagation and the two transfer errors.
They hold uniformly for both macro grids N and M on a plate. -/
structure RouteBalance (N θ U : ℝ) : Prop where
  positive : 2 ≤ N
  factor : 1024 ≤ N^θ
  radius : 8 ≤ N^(1/50:ℝ)
  variance : 32*U ≤ Real.sqrt N

theorem RouteBalance.eventually {θ : ℝ} (hθ : 0 < θ) (U : ℝ) :
    ∀ᶠ N in atTop, RouteBalance N θ U := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop 1024),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/50 by norm_num)).eventually (eventually_ge_atTop 8),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).eventually (eventually_ge_atTop (32*U))] with N h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,by rw [Real.sqrt_eq_rpow]; exact h₄⟩

theorem RouteBalance.price {U W D G : ℝ} (h : RouteBalance N θ U)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/5000) (hm : N ≤ M) (hm' : M ≤ 2*N)
    (hg : 0 < G) (hg' : 2 ≤ N*G^2) (hs : 0 < σ)
    (hd : D ≤ N^(1/50:ℝ)*σ) (hw : |W/σ| ≤ U/N) :
    flatPropagation M θ G D W + 3*reserve M (duoScale N σ) ≤ N^(1/50:ℝ)*σ/8 := by
  have hn : 1 ≤ N := by linarith only [h.positive]
  have hn' := zero_lt_one.trans_le hn
  have hm₁ := hn.trans hm
  have hm₀ := hn'.trans_le hm
  have hv : 1024 ≤ M^θ := h.factor.trans (Real.rpow_le_rpow hn'.le hm ht)
  let b := M^θ
  let Q := N^(1/50:ℝ)
  have hb : 1024 ≤ b := hv
  have hb₀ : 0 < b := by linarith only [hb]
  have hQ : 8 ≤ Q := h.radius
  have hQ₀ : 0 < Q := by linarith only [hQ]
  have hp : b^(1/8:ℝ) ≤ b/32 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hb] : 1 ≤ b)
      (by norm_num : (1:ℝ)/8 ≤ 1/2)).trans ?_
    rw [←Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_right hb hb₀.le]⟩
  have hQb : b^(1/8:ℝ) ≤ Q := by
    have hm₂ : M ≤ N^2 := by nlinarith only [mul_le_mul_of_nonneg_right h.positive hn'.le,hm']
    unfold b Q
    rw [←Real.rpow_mul hm₀.le]
    refine (Real.rpow_le_rpow hm₀.le hm₂ (by positivity : 0 ≤ θ*(1/8))).trans ?_
    rw [←Real.rpow_natCast_mul hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast;linarith only [hu])
  have h₁ : b^(1/8:ℝ)*(b⁻¹*D) ≤ Q*σ/32 := by
    calc
      _ ≤ b^(1/8:ℝ)*(b⁻¹*(Q*σ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
      _ ≤ b/32*(b⁻¹*(Q*σ)) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by field_simp; ring
  have hgn : 1 ≤ Real.sqrt N * G := by
    have h₁ : (Real.sqrt N * G)^2 = N*G^2 := by rw [mul_pow,Real.sq_sqrt hn'.le]
    nlinarith only [h₁,hg',show 0 ≤ Real.sqrt N * G by positivity]
  have h₂ : b^(1/8:ℝ)*(|W|/G) ≤ Q*σ/32 := by
    have hb' : |W|/G ≤ σ/32 := by
      rw [abs_div,abs_of_pos hs,div_le_div_iff₀ hs hn'] at hw
      have hgi : Real.sqrt N ≤ N*G := by
        simpa only [← mul_assoc,Real.mul_self_sqrt hn'.le,mul_one] using
          mul_le_mul_of_nonneg_left hgn (Real.sqrt_nonneg N)
      rw [div_le_iff₀ hg]
      apply le_of_mul_le_mul_right _ hn'
      linarith only [hw,mul_le_mul_of_nonneg_right (h.variance.trans hgi) hs.le]
    exact (mul_le_mul hQb hb' (by positivity) hQ₀.le).trans_eq (by ring)
  have h₃ : reserve M (duoScale N σ) ≤ Q*σ/64 := by
    have hu' : M^(1/5000:ℝ)*M^(-1/8:ℝ)*Tangent.Origin.root N^10 ≤ 1 := by
      unfold Tangent.Origin.root
      rw [←Real.rpow_mul_natCast hn'.le,← Real.rpow_add hm₀]
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn'.le hm (by norm_num : 0 ≤ (1/100:ℝ)*↑(10:ℕ)))
        (by positivity)).trans ?_
      rw [←Real.rpow_add hm₀]
      exact Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by norm_num)
    unfold reserve duoScale
    linarith only [mul_le_mul_of_nonneg_right hu' hs.le,mul_le_mul_of_nonneg_right hQ hs.le]
  change b^(1/8:ℝ)*(b⁻¹*D+|W|/G) + 3*reserve M (duoScale N σ) ≤ Q*σ/8
  rw [mul_add]
  linarith only [h₁,h₂,h₃,mul_nonneg hQ₀.le hs.le]

theorem RouteBalance.accumulate {U W D G : ℝ} (h : RouteBalance N θ U)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/5000) (hm : N ≤ M) (hm' : M ≤ 2*N)
    (hg : 0 < G) (hg' : 2 ≤ N*G^2) (hs : 0 < σ)
    (hn : 0 ≤ D) (hd : D ≤ N^(1/50:ℝ)*σ) (hw : |W/σ| ≤ U/N)
    {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {a b c : Y → ℂ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ)
    (h₁ : eLpNorm a 128 μ ≤ ENNReal.ofReal
      (flatPropagation M θ G D W + reserve M (duoScale N σ)))
    (h₂ : eLpNorm b 128 μ ≤ ENNReal.ofReal (reserve M (duoScale N σ)))
    (h₃ : eLpNorm c 128 μ ≤ ENNReal.ofReal (reserve M (duoScale N σ))) :
    eLpNorm (a+b-c) 128 μ ≤ ENNReal.ofReal (N^(1/50:ℝ)*σ/8) := by
  have hn' : 0 < N := by linarith only [h.positive]
  have hm₀ := hn'.trans_le hm
  have hr : 0 ≤ reserve M (duoScale N σ) := by
    unfold reserve duoScale Tangent.Origin.root
    positivity
  have hp : 0 ≤ flatPropagation M θ G D W := by unfold flatPropagation; positivity
  have ht' : (1:ℝ≥0∞) ≤ 128 := by norm_num
  refine (eLpNorm_sub_le (ha.add hb) hc ht').trans ?_
  refine (add_le_add (eLpNorm_add_le ha hb ht') h₃).trans ?_
  refine (add_le_add (add_le_add h₁ h₂) le_rfl).trans ?_
  rw [←ENNReal.ofReal_add (add_nonneg hp hr) hr,
      ←ENNReal.ofReal_add (add_nonneg (add_nonneg hp hr) hr) hr]
  exact ENNReal.ofReal_le_ofReal (by
    linarith only [h.price ht hu hm hm' hg hg' hs hd hw])

theorem posted_from_route (d : Board g (-M,x,0) N θ M₀)
    {U : ℝ} {X : Bloc} (h : RouteBalance N θ U) (t : Regime C N θ)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/5000)
    (hg : 0 < x.2.1) (hg' : 2 ≤ N*x.2.1^2) (hs : 0 < σ) {i : ℕ} (hi : i < (endIndex))
    (hd : d.physicalReadings.D i X ≤ N^(1/50:ℝ)*σ) (hw : |d.physicalReadings.b i X/σ| ≤ U/N)
    (hr : d.PointRoute X i x.2.1 (duoScale N σ)) (z : UnitTorus × UnitTorus) :
    eLpNorm (d.posted hi X z) 128 (d.pointLaw (i+1)) ≤ ENNReal.ofReal (N^(1/50:ℝ)*σ/8) := by
  have hn : N ≤ 2*N := by linarith only [h.positive]
  rw [d.posted_eq]
  exact h.accumulate ht hu le_rfl hn hg hg' hs (d.reading_nonnegative X i hi.le).1 hd hw
    (d.moved_meas hi t X z) (d.error_meas hi t X z) (d.jump_meas hi t X z)
    (hr.free hi z) (hr.green hi z) (hr.insertion hi z)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

