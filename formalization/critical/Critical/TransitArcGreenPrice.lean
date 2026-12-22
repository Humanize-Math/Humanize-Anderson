import Critical.TangentDuoCrudeLimit
import Critical.TransitArcGreenRoutes

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance greenPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem ceiling_direction {t v : ℝ} (hN : 1 ≤ N) (ha : N ≤ A) (hJ : 1 ≤ J)
    (hσ : 0 < σ) (hm : cellMassSpeed A N J σ b t) (hL : ‖L‖ ≤ 1)
    (hv : |σ⁻¹*v| ≤ 800/Real.sqrt N) :
    let e := arcDirection b t v (σ • L)
    ∃ ξ : ℝ, ∃ Q : Coordinates.Kinetic, 0 < ξ ∧ ξ ≤ σ ∧
      cellMassSpeed A N J ξ b t ∧ ‖Q‖ ≤ 1 ∧ |ξ⁻¹*v| ≤ 800/Real.sqrt N ∧
      ξ • Q = σ • L ∧ (e = 0 ∨ ξ ≤ readingLimit A*‖e‖) ∧
      (ξ = σ ∨ (ξ = readingLimit A*‖e‖ ∧ e ≠ 0 ∧ ξ < σ)) := by
  intro e
  by_cases hu : e = 0 ∨ σ ≤ readingLimit A*‖e‖
  · exact ⟨σ,L,hσ,le_rfl,hm,hL,hv,rfl,hu,Or.inl rfl⟩
  rw [not_or,not_le] at hu
  have hn := zero_lt_one.trans_le hN
  have hA := hn.trans_le ha
  have he := norm_pos_iff.mpr hu.1
  let ξ := readingLimit A*‖e‖
  have hξ : 0 < ξ := mul_pos (readingLimit_pos A) he
  have h₀ : ‖e‖ ≤ ξ :=
    le_mul_of_one_le_left he.le ((Real.one_le_exp_iff.mpr hA.le).trans (readingLimit_ge A))
  have he' : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hs : |deriv (fun u => (b u).1) t| ≤ ‖e‖ := by
    change |e.1| ≤ ‖e‖
    rw [← Real.norm_eq_abs]
    exact norm_fst_le e
  have hv' : |v| ≤ ‖e‖ := by
    change |e.2.1| ≤ ‖e‖
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le e.2).trans he'
  have hL' : ‖σ • L‖ ≤ ‖e‖ := (norm_snd_le e.2).trans he'
  have h₂ : N < Real.exp A := by linarith only [Real.add_one_le_exp A,ha]
  refine ⟨ξ, ξ⁻¹ • (σ • L), hξ, hu.2.le, ?_, ?_, ?_, smul_inv_smul₀ hξ.ne' _,
    Or.inr le_rfl,Or.inr ⟨rfl,hu.1,hu.2⟩⟩
  · unfold cellMassSpeed
    rw [abs_mul,abs_mul,abs_inv,abs_of_pos hξ,abs_of_pos (by positivity : 0 < (Real.exp (-A))^2)]
    have hh : ξ⁻¹*|deriv (fun u => (b u).1) t| ≤ 1 :=
      (inv_mul_le_iff₀ hξ).mpr (by rw [mul_one]; exact hs.trans h₀)
    refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hh) ?_
    have he₂ : Real.exp (-A) < 1/N := by
      rw [Real.exp_neg,one_div]; exact (inv_lt_inv₀ (Real.exp_pos _) hn).mpr h₂
    exact lt_of_le_of_lt (pow_le_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA.le)) (show (2:ℕ) ≠ 0 by decide))
      (he₂.trans_le ((div_le_div_of_nonneg_right hJ hn.le).trans
        (div_le_div_of_nonneg_left (zero_le_one.trans hJ) (by positivity)
          (Real.rpow_le_self_of_one_le hN (by norm_num)))))
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hξ]
    exact (inv_mul_le_iff₀ hξ).mpr (by rw [mul_one]; exact hL'.trans h₀)
  · rw [abs_mul,abs_inv,abs_of_pos hξ,←div_eq_inv_mul]
    have hn' : Real.sqrt N ≤ N := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_self_of_one_le hN (by norm_num)
    refine le_trans (div_le_div_of_nonneg_right hv' hξ.le) ?_
    rw [div_le_div_iff₀ hξ (Real.sqrt_pos_of_pos hn)]
    unfold ξ
    have hh := mul_le_mul_of_nonneg_left ((hn'.trans h₂.le).trans (readingLimit_ge A)) he.le
    linarith only [hh,mul_pos (readingLimit_pos A) he]

private theorem reserve_price {M ξ : ℝ} (hm : 0 ≤ M) (h : ξ ≤ σ) :
    reserve M (duoScale N ξ) ≤ reserve M (duoScale N σ) := by
  have hh : duoScale N ξ ≤ duoScale N σ :=
    mul_le_mul_of_nonneg_left h (by positivity)
  unfold reserve
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by norm_num)

theorem PairedSamples.dilate {ξ : ℝ} {d : Board g (-M,x,0) N θ M₀}
    {p : FlatBoard d.room.self_of_nhds θ D₀} (hh : d.PairedSamples p e ξ)
    (h : ξ ≤ σ) : d.PairedSamples p e σ := by
  have hn := (zero_le_one.trans d.fit.positive.le)
  have he := reserve_price (N:=N) hn h
  have he' := reserve_price (N:=N) (hn.trans d.fit.low) h
  constructor
  · intro X i hi z
    exact (hh.free i hi z).trans (ENNReal.ofReal_le_ofReal (add_le_add_left he _))
  intro Y i hi
  have ht := hh.tail i hi
  exact ⟨fun z => (ht.free z).mono (add_le_add_left he' _),
    fun z => (ht.green z).mono he',fun z => (ht.jump z).mono he'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
