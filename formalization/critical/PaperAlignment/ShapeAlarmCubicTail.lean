import PaperAlignment.ShapeAlarmCubicThin
import Critical.TangentThirdFixedColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicTail : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open Tangent Gauge.Shot
open Outer.Residual
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "s₀" => (F.pinned r₀)
variable {y l R L K C J M τ σ ρ κ : ℝ} {E : Set (ℕ → Ω)}
  {x x' : UnitTorus} {f g : H}

open Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Gauge.Room Outer.Modulation Alarm.OffBall.Collar Outer
local notation "ν₁" => Seed.product P

theorem shape_jet_second (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    Paid (ν₁) (fun z => tailField ψ (Seed.copy W 0) h.data.i h.data.g D z ^ 2) (Real.exp (-900*A)) := by
  obtain ⟨D,hD,ht⟩ := tail_second ψ (Seed.copy W 0)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop (16416:ℝ),eventually_ge_atTop D,
    eventually_ge_atTop (2*(ψ.radius+3))] with N hn hd hk
  intro φ A θ s w h hw p
  have hl := p.low.trans hw.1
  have he : N ≤ h.data.i.length := hl.trans (record_length h.pos w.2.1).ge
  have hu := he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hi := Charge.point_clear ψ (hk.trans hl) h.data
  have hr := ht (p.positive.le.trans he) (hn.trans hu) hi h.data.g_positive
    (h.plate_strength hw p).2.2
  refine hr.raise ?_
  rw [← mul_one_div,Seed.inv_sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hd.trans hu) (Real.exp_pos _).le) 2) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have ha : A ≤ h.data.i.length := hw.1.trans (record_length h.pos w.2.1).ge
  linarith only [ha,s.pos]

theorem angular_envelope (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ N in atTop, ∀ {A θ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (h : (F.pinned r₀).Room w), w ∈ Plate β J A → Fit N A θ →
    ∃ Y : (ℕ → Ω) → ℝ, Measurable Y ∧ (∀ z, 0 ≤ Y z) ∧
      Paid (Seed.product P) Y (Real.exp (-800*A)) ∧
      ∀ᵐ z ∂ν₀, inputFee h 0 1 z ^ 2 ≤ 4*(U/h.data.i.ε^2)^2 + Y z := by
  obtain ⟨D,hD,h₀⟩ := shape_jet_second W ψ m B J
  obtain ⟨X,hX,h₁⟩ := shape_jet_second W φ m B J
  refine ⟨D+X,by positivity,?_⟩
  filter_upwards [h₀,h₁,eventually_ge_atTop (8:ℝ)] with N hu hv hn
  intro A θ F r₀ w h hw p
  let Y (η : UnitTorusMollifier) (D : ℝ) := tailField η (Seed.copy W 0) h.data.i h.data.g D
  have hm (η : UnitTorusMollifier) (D : ℝ) : Measurable (Y η D) := by
    have hh := (η.measurable_sample (Seed.copy W 0) h.data.i.ε).norm.const_mul h.data.g
    exact Measurable.ite (measurableSet_le hh measurable_const) measurable_const hh
  refine ⟨fun z => 4*Y ψ D z^2+4*Y φ X z^2,
    ((hm ψ D).pow_const 2 |>.const_mul _).add ((hm φ X).pow_const 2 |>.const_mul _),
    fun _ => by positivity,?_,?_⟩
  · refine (((hu h hw p).mul (by norm_num : (0:ℝ) ≤ 4)).add
      ((hv h hw p).mul (by norm_num : (0:ℝ) ≤ 4))).raise ?_
    rw [← add_mul]
    have hh := (hn.trans p.low).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    refine (mul_le_mul_of_nonneg_right (show (4:ℝ)+4 ≤ Real.exp A by norm_num;exact hh)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [(F.pinned r₀).pos]
  filter_upwards with z
  have he : inputFee h 0 1 z = h.data.g * ‖ψ.sample (Seed.copy W 0) h.data.i.ε z -
      φ.sample (Seed.copy W 0) h.data.i.ε z‖ := by simp [inputFee]
  have hh : inputFee h 0 1 z ≤ (D+X)/h.data.i.ε^2 + |Y ψ D z| + |Y φ X z| := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h.data.g_positive.le).trans ?_
    rw [mul_add]
    refine (add_le_add (tail_norm ψ _ hD.le z) (tail_norm φ _ hX.le z)).trans_eq ?_
    unfold Y
    ring
  refine (pow_le_pow_left₀ (inputFee_nonneg h 0 1 z) hh 2).trans ?_
  have h₂ (a b c : ℝ) : (a+b+c)^2 ≤ 4*a^2+(4*b^2+4*c^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),sq_nonneg a,
      sq_nonneg b,sq_nonneg c]
  simpa only [sq_abs] using h₂ ((D+X)/h.data.i.ε^2) |Y ψ D z| |Y φ X z|

variable (h : (F.pinned r₀).Room w)
theorem angular_split (hE : MeasurableSet E) (he : (ν₀).real Eᶜ ≤ Real.exp (-100*A))
    (hA : 1 ≤ A)
    (hu : 0 ≤ K) (hk : σ^2*(4*K+2) ≤ allowance β A)
    {Y : (ℕ → Ω) → ℝ} (hm : Measurable Y) (hn : ∀ z, 0 ≤ Y z)
    (hp : Paid (Seed.product P) Y (Real.exp (-800*A)))
    (hw : ∀ᵐ z ∂ν₀, inputFee h 0 1 z ^ 2 ≤ 4*K^2 + Y z) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ S ⊆ E ∧ (ν₀).real Sᶜ ≤ Real.exp (-64*A) ∧
      (∀ᵐ z ∂(ν₀).restrict S, σ^2*inputFee h 0 1 z ≤ allowance β A) ∧
      Paid (Seed.product P) (Sᶜ.indicator (fun z => (E.indicator (inputFee h 0 1) z)^2))
        (2*Real.exp (-800*A)) := by
  let F := {z | 4*K^2 + 1 < Y z}
  have hf : MeasurableSet F := measurableSet_lt measurable_const hm
  let S := E ∩ Fᶜ
  have hs : MeasurableSet S := hE.inter hf.compl
  refine ⟨S,hs,inter_subset_left,?_,?_,?_⟩
  · have hh : (ν₀).real F ≤ Real.exp (-800*A) := by
      have hh : Paid (Seed.product P) (F.indicator (fun _ => 1)) (Real.exp (-800*A)) := by
        refine hp.mono (.of_forall fun z => ?_)
        by_cases hz : z ∈ F
        · rw [indicator_of_mem hz,abs_one,abs_of_nonneg (hn z)]
          exact (le_add_of_nonneg_left (by positivity : 0 ≤ 4*K^2)).trans (le_of_lt hz)
        · rw [indicator_of_not_mem hz,abs_zero]
          exact abs_nonneg _
      have ht := hh.integral
      rwa [integral_indicator hf,setIntegral_const,smul_eq_mul,mul_one,
        abs_of_nonneg measureReal_nonneg] at ht
    rw [show Sᶜ = Eᶜ ∪ F by unfold S;rw [compl_inter,compl_compl]]
    refine (measureReal_union_le _ _).trans ((add_le_add he hh).trans ?_)
    have hl := Real.exp_le_exp.mpr (by linarith only [hA] : -800*A ≤ -100*A)
    have h₀ : 2 ≤ Real.exp (36*A) := (show 2 ≤ 36*A+1 by linarith only [hA]).trans
      (Real.add_one_le_exp _)
    refine (add_le_add le_rfl hl).trans ?_
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add];congr 1;ring)
  · filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hw] with z hz hz'
    have hh : Y z ≤ 4*K^2 + 1 := not_lt.mp hz.2
    exact (mul_le_mul_of_nonneg_left (le_of_sq_le_sq
      (by nlinarith only [hz',hh,hu,sq_nonneg K]) (by positivity : 0 ≤ 4*K+2)) (sq_nonneg _)).trans hk
  · refine (hp.mul (by norm_num : (0:ℝ) ≤ 2)).mono ?_
    filter_upwards [hw] with z hz
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (hn z))]
    by_cases h₀ : z ∈ Sᶜ
    · rw [indicator_of_mem h₀,abs_of_nonneg (sq_nonneg _)]
      by_cases h₁ : z ∈ E
      · rw [indicator_of_mem h₁]
        have h₂ : 4*K^2+1 < Y z := not_not.mp fun h₂ => h₀ ⟨h₁,h₂⟩
        linarith only [hz,h₂]
      rw [indicator_of_not_mem h₁]
      rw [show (0:ℝ)^2=0 by norm_num]
      exact mul_nonneg (by norm_num) (hn z)
    rw [indicator_of_not_mem h₀,abs_zero]
    exact mul_nonneg (by norm_num) (hn z)

end ShapeGauges
end Critical.Shield.Method.Vary
end
