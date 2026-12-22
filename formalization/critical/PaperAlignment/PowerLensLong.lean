import PaperAlignment.PowerLensTwins
import PaperAlignment.PowerLensOuter
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensLongInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



variable {x : UnitTorus} {z z' : ℕ → Ω}
local notation "UV" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)
open Shot

local notation "obsR" => Real.exp y
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e


variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {V : Input} {F : ℝ} {a : PT}



variable {γ η U : ℝ}

variable {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100)
theorem lens_long_delta
    (h : d.NearInputs e V x R (J*Real.exp (-(γ*(R/obsR)))) z z')
    (hx : dist x a.1 ≤ R/240) (hy : dist x a.2 ≤ R/240)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hS : (obsA).S ≤ A^i*s.startTime) (hJ : 0 ≤ J)
    (hη : η ≤ lensDecay q hσ₁ uσ₁/10) (hγ : η ≤ γ)
    (hp : RateProbes s K) (hj : (1+allGain m K)^(s.grid.firstFace y) ≤ A^l)
    (hD : 0 ≤ F)
    (h₀' : d.firstCharge x R y z z' V ≤
      F*(A^l*((h₀).width z+(h₀).width z'))*shortSize s V*earlierDecayFloor η (historyExponent m*A) (R/obsR)) :
    let Y := ((1+2*F)*A^(i+l)*s.startTime)*((h₀).width z+(h₀).width z')
    ‖d.lensFirstEntry e hσ₁ V a z'-d.lensFirstEntry e hσ₁ V a z‖ ≤
      initialCost β (lensCost q hσ₁ uσ₁) (q.setup.potential*A^i) J Y *
        shortSize s V * earlierDecayFloor η (historyExponent m*A) (R/obsR) := by
  intro Y
  let Y₀ := A^(i+l)*s.startTime*((h₀).width z+(h₀).width z')
  have hh := d.lens_first_at e hσ₁ uσ₁ h hx hy
  obtain ⟨hs,hR,hF,hg',_,ht⟩ := h
  have hC := lensCost_pos hσ₁ uσ₁ q
  have ha := s.pos
  have hb := q.beta
  have hc := q.setup.bound
  have ht₁ := s.startTime_pos
  have h₁ := (obsA).positive
  have hw := (h₀).width_nn z
  have hw' := (h₀).width_nn z'
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hV := shortSize_nn s V
  have hU : ‖kinetic V.2.1‖ ≤ shortSize s V := le_add_of_nonneg_left (by positivity)
  have he (v : ℕ → Ω) : (obsA).S*‖(obsA).b.V v‖ ≤ q.setup.potential*A^i :=
    (mul_le_mul hS ((h₀).bounded e.bound (restore W v)) (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp; ring)

  have hY₀ : 0 ≤ Y₀ := by unfold Y₀; positivity
  have hY' : Y₀ ≤ Y := by
    refine (le_mul_of_one_le_left hY₀ (le_add_of_nonneg_right
      (by positivity : 0 ≤ 2*F))).trans_eq ?_
    unfold Y₀ Y
    ring
  let T (u) := d.firstVariation y V u
  have hi (v : ℕ → Ω) : ‖T v‖ ≤ A^l*shortSize s V*(h₀).width v := by
    have hu := early_vector (h₀) e.bound hg hp v V
    rw [d.first_jet (y:=y), Real.norm_of_nonneg ((h₀).width_nn v)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hV)
      ((h₀).width_nn v))
  have hj' : (obsA).S*‖T z'‖ ≤ Y*shortSize s V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hY' hV)
    refine (mul_le_mul hS ((hi _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hw) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold Y₀
    rw [pow_add]
    ring
  have hl : (obsA).S*‖T z'-T z‖ ≤ Y₀*shortSize s V :=
    (mul_le_mul hS ((norm_sub_le _ _).trans (add_le_add (hi z') (hi z)))
      (norm_nonneg _) (by positivity)).trans_eq (by unfold Y₀;rw [pow_add];ring)
  have hk : (obsA).S*‖(obsA).b.V z'-(obsA).b.V z‖ ≤ 2*(q.setup.potential*A^i) := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h₁.le).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add (he _) (he _)
  have hq : earlierLegFee (obsA) z' V.2.1 (T z') ≤
      ((8*(β+q.setup.potential*A^i+1)+Y)/β)*shortSize s V := by
    have hh := he z'
    rw [mul_comm] at hh
    unfold earlierLegFee
    refine (div_le_div_of_nonneg_right (add_le_add (mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hh) le_rfl)
        (by norm_num : (0:ℝ) ≤ 8)) hU (norm_nonneg _) (by positivity)) hj') hb.le).trans_eq ?_
    ring

  have h₂ := earlier_gain_floor (A:=historyExponent m*A) (Real.exp_pos y) hR h₁ hη hJ hk
    (show (obsA).S * (J*Real.exp (-(γ*(R/obsR)))/(obsA).S) ≤ _ by
      rw [mul_div_cancel₀ _ h₁.ne']
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right hγ
          (div_nonneg hR (Real.exp_pos _).le))))) hJ)
  have he : (obsA).S*d.firstCharge x R y z z' V ≤
      F*Y₀*shortSize s V*earlierDecayFloor η (historyExponent m*A) (R/obsR) := by
    refine (mul_le_mul hS h₀' (by unfold firstCharge; exact innerCharge_nonneg)
      (by positivity)).trans_eq ?_
    unfold Y₀
    rw [pow_add]
    ring
  have h₃ := earlier_gain_floor (Real.exp_pos y) hR h₁ hη (by positivity) hl he
  rw [show (Y₀*shortSize s V+2*(F*Y₀*shortSize s V))*earlierDecayFloor η (historyExponent m*A) (R/obsR) =
    Y*(shortSize s V*earlierDecayFloor η (historyExponent m*A) (R/obsR)) by unfold Y₀ Y; ring] at h₃
  exact hh.trans (earlier_bill_bound hb hC.le (by positivity) hJ hY
    ((norm_nonneg _).trans (earlier_marked_norm (obsA) z' V.2.1 (T z')))
    h₂ h₃ hq (Real.exp_pos _).le rfl)


theorem lens_long_moment (hn : 0 < n)
    (ht : Bound ν₀ n (h₀).width (A^5/s.startTime))
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hS : (obsA).S ≤ A^i*s.startTime) (hJ : 0 ≤ J)
    (hη : η ≤ lensDecay q hσ₁ uσ₁/10) (hγ : η ≤ γ)
    (hp : RateProbes s K) (hj : (1+allGain m K)^(s.grid.firstFace y) ≤ A^l)
    (hD : 0 ≤ F) (x : UnitTorus) (R U : ℝ) :
    ∃ Y : ((ℕ → Ω) × (ℕ → Ω)) → ℝ,
      Bound (twins W (testing U x)) n Y (lensFirstTariff hσ₁ uσ₁ q A J F i l) ∧
      ∀ p : (ℕ → Ω) × (ℕ → Ω), ∀ (V : Input),
        d.NearInputs e V x R (J*Real.exp (-(γ*(R/obsR)))) p.1 p.2 →
        d.firstCharge x R y p.1 p.2 V ≤
          F*(A^l*((h₀).width p.1+(h₀).width p.2))*shortSize s V*earlierDecayFloor η (historyExponent m*A) (R/obsR) →
        ∀ a : PT, dist x a.1 ≤ R/240 → dist x a.2 ≤ R/240 →
        ‖d.lensFirstEntry e hσ₁ V a p.2-d.lensFirstEntry e hσ₁ V a p.1‖ ≤
          Y p * shortSize s V * earlierDecayFloor η (historyExponent m*A) (R/obsR) := by
  have ha := s.pos
  have hb := q.setup.bound
  have hc := lensCost_pos hσ₁ uσ₁ q
  have hT := s.startTime_pos
  let μ := twins W (testing U x)
  let H := (OffBall.rawInfo W (testing U x)).le
  have hh := initialCost_pair (ν:=μ) q.beta hc.le
    (by positivity : 0 ≤ q.setup.potential*A^i) hJ hn ht (Twin.first ν₀ H) (Twin.second ν₀ H)
    (by positivity : 0 ≤ (1+2*F)*A^(i+l)*s.startTime)
  rw [show (1+2*F)*A^(i+l)*s.startTime*(A^5/s.startTime+A^5/s.startTime) =
    (1+2*F)*(2*A^(i+l+5)) by rw [pow_add _ (i+l)];field_simp;ring] at hh
  refine ⟨_,hh,?_⟩
  intro p V h h₀' a hx hy
  exact d.lens_long_delta e hσ₁ uσ₁ h hx hy hg hS hJ hη hγ hp hj hD h₀'


theorem lens_decay_floor {b A r γ R ξ α T δ t : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hu : R ≤ U) (hT : 0 ≤ T)
    (hγ : δ ≤ γ) (hη : δ ≤ η) (hα : δ ≤ α/4) (hd : 0 < δ)
    (hξ : b+22 ≤ ξ) (hA : 0 ≤ A) (ht : Real.exp (-(6*A)) ≤ t) :
    let E := (T+1)*earlierDecayFloor δ (b*A) (R/r)
    let c := earlierRateScale α ξ A (U/4/r)
    T*Real.exp (-(η*(U/r))) ≤ E ∧ Real.exp (-(γ*(R/r))) ≤ E ∧
      1/c ≤ E ∧ Real.exp (-ξ*A) ≤ t*E := by
  intro E c
  have he : earlierDecayFloor δ (b*A) (R/r) ≤ E :=
    le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left hT)
  have h₀₀ := div_nonneg hR hr.le
  have h₁ := div_le_div_of_nonneg_right hu hr.le
  have hh : Real.exp (-(b*A)) ≤ earlierDecayFloor δ (b*A) (R/r) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  refine ⟨mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity : 0 ≤ T+1),
    le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) he,le_trans ?_ he,?_⟩
  · exact (min_le_left _ _).trans (mul_le_mul hη h₁ h₀₀ (hd.trans_le hη).le)
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hγ h₀₀)
  · rw [one_div]
    unfold c earlierRateScale earlierDecayFloor
    rw [←Real.exp_neg,Real.exp_le_exp,neg_le_neg_iff]
    refine le_min ?_ ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [hξ]) hA))
    rw [show α*(U/4/r) = α/4*(U/r) by ring]
    exact (min_le_left _ _).trans (mul_le_mul hα h₁ h₀₀ (hd.trans_le hα).le)
  refine le_trans ?_ (mul_le_mul ht (hh.trans he) (Real.exp_pos _).le ((Real.exp_pos _).le.trans ht))
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hξ hA,hA]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
